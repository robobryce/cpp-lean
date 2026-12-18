import CppStd.Exec.Part04.TaskState

/-!
# [task.promise] Class `task::promise_type`
-/

namespace CppStd.Exec.Part04

/-! ### [task.promise]/1 Vocabulary -/

/-- Events in the lifetime of a `task` coroutine's promise: destroying the
coroutine state and invoking a completion operation on the receiver. -/
inductive TaskPromiseEvent (T P : Type) where
  /-- `st.handle.destroy()`. -/
  | destroy (h : CoroutineHandle P)
  /-- A completion operation on `st.rcvr`. -/
  | complete (c : Completion T ExceptionPtr)
  deriving Repr

/-- [task.promise]/1: `STATE(prom)`, `RCVR(prom)` and `SCHED(prom)` are the
associations made by `task::state<Rcvr>::start`; the promise's member functions
are specified in terms of them. They are the fields of the state. -/
def TaskState.stateOf (st : TaskState T OwnEnv EnvT P Rcvr) : TaskState T OwnEnv EnvT P Rcvr := st
def TaskState.rcvrOf (st : TaskState T OwnEnv EnvT P Rcvr) : Rcvr := st.rcvr

/-! ### `get_return_object` ([task.promise]/2) -/

/-- `get_return_object()` returns a `task` whose `handle` is
`coroutine_handle<promise_type>::from_promise(*this)`. -/
def TaskPromise.getReturnObject (fromPromise : P → CoroutineHandle P) (p : P) : Task P :=
  ⟨fromPromise p⟩

theorem TaskPromise.getReturnObject_promise (fromPromise : P → CoroutineHandle P)
    (hp : ∀ p, (fromPromise p).promise = p) (p : P) :
    (TaskPromise.getReturnObject fromPromise p).handle.promise = p := hp p

/-- `initial_suspend()` is `suspend_always`. -/
def TaskPromise.initialSuspend : Unit := ()

/-! ### `final_suspend()` ([task.promise]/3) -/

/-- The completion the `final_suspend` awaitable arranges: `set_error(move(rcvr), move(error))`
if `bool(error)` is `true`, otherwise `set_value(move(rcvr))` if `T` is
`void`, and otherwise `set_value(move(rcvr), *std::move(result))`. -/
def finalSuspendCompletion (isVoid : Bool) (st : TaskState T OwnEnv EnvT P Rcvr) :
    Completion T ExceptionPtr :=
  match st.error with
  | some e => .error e
  | none => .value (if isVoid then none else st.result)

/-- The asynchronous completion first destroys the coroutine state and then
invokes the completion operation. -/
def TaskState.finalSuspend (isVoid : Bool) (st : TaskState T OwnEnv EnvT P Rcvr) :
    List (TaskPromiseEvent T P) :=
  [.destroy st.handle, .complete (finalSuspendCompletion isVoid st)]

theorem finalSuspendCompletion_error (isVoid : Bool) (st : TaskState T OwnEnv EnvT P Rcvr)
    (e : ExceptionPtr) (h : st.error = some e) :
    finalSuspendCompletion isVoid st = .error e := by simp [finalSuspendCompletion, h]

theorem finalSuspendCompletion_void (st : TaskState T OwnEnv EnvT P Rcvr)
    (h : st.error = none) : finalSuspendCompletion true st = .value none := by
  simp [finalSuspendCompletion, h]

theorem finalSuspendCompletion_value (st : TaskState T OwnEnv EnvT P Rcvr) (v : T)
    (h : st.error = none) (hr : st.result = some v) :
    finalSuspendCompletion false st = .value (some v) := by
  simp [finalSuspendCompletion, h, hr]

/-- The completion is an error iff an error was captured. -/
theorem finalSuspendCompletion_is_error_iff (isVoid : Bool) (st : TaskState T OwnEnv EnvT P Rcvr) :
    (∃ e, finalSuspendCompletion isVoid st = .error e) ↔ st.error.isSome = true := by
  cases h : st.error with
  | none => simp [finalSuspendCompletion, h]
  | some e => simp [finalSuspendCompletion, h]

/-- The coroutine state is destroyed before the completion operation. -/
theorem TaskState.finalSuspend_order (isVoid : Bool) (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.finalSuspend isVoid st =
      [.destroy st.handle, .complete (finalSuspendCompletion isVoid st)] := rfl

/-! ### `yield_value(with_error<Err>)` ([task.promise]/4-5) -/

/-- [task.promise]/4 (mandates): `std::move(err.error)` is convertible to
exactly one of the `set_error_t` argument types of `error_types`; that type is
`Cerr`. `none` when the mandate fails. -/
def uniqueConvertible (convertibleTo : Err → Bool) (es : List Err) : Option Err :=
  match es.filter convertibleTo with
  | [e] => some e
  | _ => none

theorem uniqueConvertible_unique {convertibleTo : Err → Bool} {es : List Err} {e : Err}
    (h : es.filter convertibleTo = [e]) : uniqueConvertible convertibleTo es = some e := by
  simp [uniqueConvertible, h]

theorem uniqueConvertible_none {convertibleTo : Err → Bool} {es : List Err}
    (h : (es.filter convertibleTo).length ≠ 1) :
    uniqueConvertible convertibleTo es = none := by
  unfold uniqueConvertible
  cases h' : es.filter convertibleTo with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil => rw [h'] at h; simp at h
    | cons b bs => rfl

/-- [task.promise]/5: the awaitable suspends the coroutine and completes the
operation by destroying the coroutine state and then invoking
`set_error(move(rcvr), Cerr(move(err.error)))`. `none` if the mandate fails. -/
def TaskState.yieldValue (convertibleTo : Err → Bool) (es : List Err)
    (st : TaskState T OwnEnv EnvT P Rcvr) : Option (List (TaskPromiseEvent T P)) :=
  (uniqueConvertible convertibleTo es).map fun _ =>
    [.destroy st.handle, .complete (.error default)]

/-- With exactly one convertible error type the completion is an error
completion after destroying the state. -/
theorem TaskState.yieldValue_unique {convertibleTo : Err → Bool} {es : List Err} {e : Err}
    (h : es.filter convertibleTo = [e]) (st : TaskState T OwnEnv EnvT P Rcvr) :
    ∃ evs, TaskState.yieldValue convertibleTo es st = some evs ∧
      evs.head? = some (.destroy st.handle) := by
  simp only [TaskState.yieldValue, uniqueConvertible_unique h, Option.map_some]
  exact ⟨_, rfl, rfl⟩

/-- With no convertible type, or more than one, the program is ill-formed. -/
theorem TaskState.yieldValue_illFormed {convertibleTo : Err → Bool} {es : List Err}
    (h : (es.filter convertibleTo).length ≠ 1) (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.yieldValue convertibleTo es st = none := by
  simp [TaskState.yieldValue, uniqueConvertible_none h]

/-! ### `await_transform(Sender&&)` ([task.promise]/6) -/

/-- If `start_scheduler_type` is `inline_scheduler`, returns
`as_awaitable(sndr, *this)`; otherwise `as_awaitable(affine(sndr), *this)`. -/
def TaskPromise.awaitTransform (startSchedulerType : SchedulerTypeId)
    (asAwaitable : Sender → P → Result) (affine : Sender → Sender)
    (sndr : Sender) (p : P) : Result :=
  if startSchedulerType = .inlineScheduler then asAwaitable sndr p
  else asAwaitable (affine sndr) p

theorem TaskPromise.awaitTransform_inline {asAwaitable : Sender → P → Result} {affine : Sender → Sender}
    (sndr : Sender) (p : P) :
    TaskPromise.awaitTransform .inlineScheduler asAwaitable affine sndr p = asAwaitable sndr p := by
  simp [TaskPromise.awaitTransform]

theorem TaskPromise.awaitTransform_other {asAwaitable : Sender → P → Result} {affine : Sender → Sender}
    (s : SchedulerTypeId) (h : s ≠ .inlineScheduler) (sndr : Sender) (p : P) :
    TaskPromise.awaitTransform s asAwaitable affine sndr p = asAwaitable (affine sndr) p := by
  simp [TaskPromise.awaitTransform, h]

/-! ### `unhandled_exception()` ([task.promise]/7) -/

/-- Outcome of `unhandled_exception()`: the exception is stored in
`STATE(*this).error`, or `terminate()` is called. -/
inductive UnhandledExceptionOutcome (T OwnEnv EnvT P Rcvr : Type) where
  /-- `current_exception()` stored in `error`. -/
  | stored (st : TaskState T OwnEnv EnvT P Rcvr)
  /-- `terminate()`. -/
  | terminated
  deriving Repr

/-- [task.promise]/7: if `set_error_t(exception_ptr)` is not an element of
`error_types`, calls `terminate()`; otherwise stores `current_exception()` into
`STATE(*this).error`. -/
def TaskState.unhandledException (exceptionPtrInErrorTypes : Bool) (current : ExceptionPtr)
    (st : TaskState T OwnEnv EnvT P Rcvr) : UnhandledExceptionOutcome T OwnEnv EnvT P Rcvr :=
  if exceptionPtrInErrorTypes then .stored { st with error := some current }
  else .terminated

theorem TaskState.unhandledException_stored {current : ExceptionPtr}
    (st : TaskState T OwnEnv EnvT P Rcvr) (h : exceptionPtrInErrorTypes = true) :
    TaskState.unhandledException exceptionPtrInErrorTypes current st =
      .stored { st with error := some current } := by
  simp [TaskState.unhandledException, h]

theorem TaskState.unhandledException_terminated {current : ExceptionPtr}
    (st : TaskState T OwnEnv EnvT P Rcvr) (h : exceptionPtrInErrorTypes = false) :
    TaskState.unhandledException exceptionPtrInErrorTypes current st = .terminated := by
  simp [TaskState.unhandledException, h]

/-- Storing the exception leaves everything but `error` unchanged. -/
theorem TaskState.unhandledException_stored_rcvr {current : ExceptionPtr}
    (st : TaskState T OwnEnv EnvT P Rcvr) (h : exceptionPtrInErrorTypes = true)
    (st' : TaskState T OwnEnv EnvT P Rcvr)
    (he : TaskState.unhandledException exceptionPtrInErrorTypes current st = .stored st') :
    st'.rcvr = st.rcvr ∧ st'.handle = st.handle := by
  simp only [TaskState.unhandledException, h, ite_true] at he
  cases he; simp

/-! ### `unhandled_stopped()` ([task.promise]/8-9) -/

/-- `noop_coroutine()`: the handle `unhandled_stopped()` returns; it is never
the null handle. -/
def noopCoroutine : AnyCoroutineHandle := ⟨1⟩

/-- [task.promise]/8: completes the operation by first destroying the coroutine
state and then invoking `set_stopped(move(rcvr))`. -/
def TaskState.unhandledStopped (st : TaskState T OwnEnv EnvT P Rcvr) :
    List (TaskPromiseEvent T P) :=
  [.destroy st.handle, .complete .stopped]

/-- [task.promise]/9: returns `noop_coroutine()`. -/
def TaskPromise.unhandledStoppedReturns : AnyCoroutineHandle := noopCoroutine

theorem TaskState.unhandledStopped_eq (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.unhandledStopped st = [.destroy st.handle, .complete .stopped] := rfl

/-- Like `final_suspend`, the state is destroyed before the completion. -/
theorem TaskState.unhandledStopped_destroys_first (st : TaskState T OwnEnv EnvT P Rcvr) :
    (TaskState.unhandledStopped st).head? = some (.destroy st.handle) := rfl

/-! ### `return_void()` and `return_value(V&&)` ([task.promise]/10-11) -/
-- 

/-- `return_void()`: does nothing. -/
def TaskState.returnVoid (st : TaskState T OwnEnv EnvT P Rcvr) : TaskState T OwnEnv EnvT P Rcvr := st

theorem TaskState.returnVoid_id (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.returnVoid st = st := rfl

/-- `return_value(V&& v)`: `result.emplace(std::forward<V>(v))`. -/
def TaskState.returnValue (v : T) (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState T OwnEnv EnvT P Rcvr :=
  { st with result := some v }

theorem TaskState.returnValue_result (v : T) (st : TaskState T OwnEnv EnvT P Rcvr) :
    (TaskState.returnValue v st).result = some v := rfl

theorem TaskState.returnValue_error (v : T) (st : TaskState T OwnEnv EnvT P Rcvr) :
    (TaskState.returnValue v st).error = st.error := rfl

/-- A subsequent `final_suspend` then yields the value. -/
theorem TaskState.returnValue_finalSuspend (v : T) (st : TaskState T OwnEnv EnvT P Rcvr)
    (h : st.error = none) :
    finalSuspendCompletion false (TaskState.returnValue v st) = .value (some v) := by
  have he : (TaskState.returnValue v st).error = none := by rw [TaskState.returnValue_error, h]
  have hr : (TaskState.returnValue v st).result = some v := TaskState.returnValue_result v st
  simp [finalSuspendCompletion, he, hr]

/-! ### `get_env()` ([task.promise]/12) -/

/-- Result of a query on the promise's environment. -/
inductive PromiseQueryResult (R EnvT : Type) where
  /-- `start_scheduler_type(SCHED(*this))`. -/
  | startScheduler (s : Scheduler R)
  /-- An allocator. -/
  | allocator (a : AllocatorTypeId)
  /-- A stop token. -/
  | stopToken (t : StopToken)
  /-- `STATE(*this).environment.query(q, a...)`, forwarded. -/
  | forwarded (env : EnvT)
  /-- The query is ill-formed on this environment. -/
  | illFormed
  deriving Repr

/-- [task.promise]/12: `env.query(get_start_scheduler)` returns
`start_scheduler_type(SCHED(*this))`; `env.query(get_allocator)` returns
`allocator_type(get_allocator(get_env(RCVR(*this))))` if well-formed and
`allocator_type()` otherwise; `env.query(get_stop_token)` returns
`STATE(*this).get-stop-token()`; any other forwarding query `q` for which
`STATE(*this).environment.query(q, a...)` is well-formed is forwarded;
otherwise the query is ill-formed. -/
def TaskState.promiseQuery (q : Query) (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (sameTokenTypes : Bool) (rcvrToken : StopToken)
    (envQuery : EnvT → Option EnvT) (st : TaskState T OwnEnv EnvT P Rcvr) :
    PromiseQueryResult R EnvT :=
  if q = Query.getStartScheduler then .startScheduler sched
  else if q = Query.getAllocator then .allocator (allocFromRcvr.getD .allocatorByte)
  else if q = Query.getStopToken then
    .stopToken (TaskState.getStopToken sameTokenTypes rcvrToken st).1
  else if q.forwarding then
    match envQuery st.environment with
    | some e => .forwarded e
    | none => .illFormed
  else .illFormed

theorem TaskState.promiseQuery_startScheduler (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (sameTokenTypes : Bool) (rcvrToken : StopToken)
    (envQuery : EnvT → Option EnvT) (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.promiseQuery Query.getStartScheduler sched allocFromRcvr sameTokenTypes rcvrToken envQuery st =
      .startScheduler sched := by
  simp [TaskState.promiseQuery]

theorem TaskState.promiseQuery_allocator_from_rcvr (sched : Scheduler R) (a : AllocatorTypeId)
    (sameTokenTypes : Bool) (rcvrToken : StopToken) (envQuery : EnvT → Option EnvT)
    (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.promiseQuery Query.getAllocator sched (some a) sameTokenTypes rcvrToken envQuery st =
      .allocator a := by
  simp [TaskState.promiseQuery, Query.getStartScheduler, Query.getAllocator, Query.getStopToken,
    TaskState.getStopToken]

/-- `allocator_type()` is used when the receiver's environment gives no allocator. -/
theorem TaskState.promiseQuery_allocator_default (sched : Scheduler R)
    (sameTokenTypes : Bool) (rcvrToken : StopToken) (envQuery : EnvT → Option EnvT)
    (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.promiseQuery Query.getAllocator sched none sameTokenTypes rcvrToken envQuery st =
      .allocator .allocatorByte := by
  simp [TaskState.promiseQuery, Query.getStartScheduler, Query.getAllocator, Query.getStopToken]

/-- The stop token query is `get-stop-token()` of the state. -/
theorem TaskState.promiseQuery_stopToken (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (rcvrToken : StopToken) (envQuery : EnvT → Option EnvT)
    (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.promiseQuery Query.getStopToken sched allocFromRcvr true rcvrToken envQuery st =
      .stopToken rcvrToken := by
  simp [TaskState.promiseQuery, TaskState.getStopToken, Query.getStartScheduler, Query.getAllocator, Query.getStopToken]

/-- Non-forwarding queries other than the three above are ill-formed. -/
theorem TaskState.promiseQuery_nonForwarding_illFormed (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (sameTokenTypes : Bool) (rcvrToken : StopToken)
    (envQuery : EnvT → Option EnvT) (st : TaskState T OwnEnv EnvT P Rcvr) (q : Query)
    (h1 : q ≠ Query.getStartScheduler) (h2 : q ≠ Query.getAllocator)
    (h3 : q ≠ Query.getStopToken) (hf : q.forwarding = false) :
    TaskState.promiseQuery q sched allocFromRcvr sameTokenTypes rcvrToken envQuery st = .illFormed := by
  simp [TaskState.promiseQuery, h1, h2, h3, hf]

/-- Forwarding queries are forwarded when well-formed on `environment`. -/
theorem TaskState.promiseQuery_forwarded (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (sameTokenTypes : Bool) (rcvrToken : StopToken)
    (envQuery : EnvT → Option EnvT) (st : TaskState T OwnEnv EnvT P Rcvr) (q : Query) (e : EnvT)
    (h1 : q ≠ Query.getStartScheduler) (h2 : q ≠ Query.getAllocator)
    (h3 : q ≠ Query.getStopToken) (hf : q.forwarding = true)
    (he : envQuery st.environment = some e) :
    TaskState.promiseQuery q sched allocFromRcvr sameTokenTypes rcvrToken envQuery st = .forwarded e := by
  simp [TaskState.promiseQuery, h1, h2, h3, hf, he]

/-- A forwarding query that is not well-formed on `environment` is ill-formed. -/
theorem TaskState.promiseQuery_forwarded_illFormed (sched : Scheduler R)
    (allocFromRcvr : Option AllocatorTypeId) (sameTokenTypes : Bool) (rcvrToken : StopToken)
    (envQuery : EnvT → Option EnvT) (st : TaskState T OwnEnv EnvT P Rcvr) (q : Query)
    (h1 : q ≠ Query.getStartScheduler) (h2 : q ≠ Query.getAllocator)
    (h3 : q ≠ Query.getStopToken) (hf : q.forwarding = true)
    (he : envQuery st.environment = none) :
    TaskState.promiseQuery q sched allocFromRcvr sameTokenTypes rcvrToken envQuery st = .illFormed := by
  simp [TaskState.promiseQuery, h1, h2, h3, hf, he]

/-! ### `operator new` / `operator delete` ([task.promise]/13-19) -/

/-- `STDCPP_DEFAULT_NEW_ALIGNMENT__` ([support.dynamic]): assumed at least `1`. -/
structure NewAlignment where
  /-- The alignment (and size) of the exposition-only type `U`. -/
  align : Nat
  /-- Alignment is at least one byte. -/
  align_pos : align ≥ 1
  deriving Repr

/-- The smallest number of `U` objects (each of size `align`) sufficient to
provide `size` bytes of storage ([task.promise]/16). -/
def NewAlignment.unitsFor (al : NewAlignment) (size : Nat) : Nat :=
  (size + al.align - 1) / al.align

/-- The array is large enough. -/
theorem NewAlignment.unitsFor_sufficient (al : NewAlignment) (size : Nat) :
    size ≤ al.unitsFor size * al.align := by
  have hpos : 0 < al.align := Nat.lt_of_lt_of_le al.align_pos (Nat.le_refl _)
  have h := Nat.div_add_mod (size + al.align - 1) al.align
  have hr : (size + al.align - 1) % al.align < al.align := Nat.mod_lt _ hpos
  rw [Nat.mul_comm]
  simp only [NewAlignment.unitsFor]
  omega

/-- It is the smallest such array. -/
theorem NewAlignment.unitsFor_least (al : NewAlignment) (size n : Nat)
    (h : n < al.unitsFor size) : n * al.align < size := by
  have hpos : 0 < al.align := Nat.lt_of_lt_of_le al.align_pos (Nat.le_refl _)
  have h' : (n + 1) * al.align ≤ size + al.align - 1 :=
    (Nat.le_div_iff_mul_le (x := n + 1) (y := size + al.align - 1) hpos).mp (by
      have h' : n < (size + al.align - 1) / al.align := h
      omega)
  rw [Nat.succ_mul] at h'
  omega

/-- A storage block allocated for a coroutine state: its size, the allocator
used (`palloc`, rebound from `alloc` to `U`), and the array of `U`s. -/
structure CoroutineAllocation where
  /-- The `size` argument of `operator new`. -/
  size : Nat
  /-- The allocator the block was allocated with (`allocator_equal` to it). -/
  alloc : AllocatorTypeId
  /-- Number of `U`s allocated. -/
  units : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [task.promise]/16: initializes `palloc` with `alloc` and allocates the
smallest array of `U` sufficient for `size` bytes, plus bookkeeping. -/
def TaskPromise.newWith (al : NewAlignment) (alloc : AllocatorTypeId) (size : Nat) :
    CoroutineAllocation :=
  ⟨size, alloc, al.unitsFor size⟩

/-- [task.promise]/13: `operator new(size_t size)` is
`operator new(size, allocator_arg, allocator_type())`. -/
def TaskPromise.newDefault (al : NewAlignment) (size : Nat) : CoroutineAllocation :=
  TaskPromise.newWith al .allocatorByte size

theorem TaskPromise.newDefault_eq (al : NewAlignment) (size : Nat) :
    TaskPromise.newDefault al size = TaskPromise.newWith al .allocatorByte size := rfl

/-- [task.promise]/17: returns a pointer to the allocated storage, which is
large enough for the coroutine state. -/
theorem TaskPromise.newWith_sufficient (al : NewAlignment) (alloc : AllocatorTypeId) (size : Nat) :
    size ≤ (TaskPromise.newWith al alloc size).units * al.align :=
  al.unitsFor_sufficient size

/-- [task.promise]/15 (mandates): `allocator_traits<PAlloc>::pointer` is a
pointer type; `allocator_equal(palloc, palloc')` compares allocators. -/
structure ReboundAllocator where
  /-- `allocator_traits<PAlloc>::pointer` is a pointer type. -/
  pointerIsPointer : Prop
  /-- Equality of allocators; the deallocation must use an allocator equal to
  the one used to allocate ([task.promise]/19). -/
  allocatorEqual : AllocatorTypeId → AllocatorTypeId → Bool
  /-- Equality is reflexive. -/
  allocatorEqual_refl : ∀ a, allocatorEqual a a = true

/-- [task.promise]/18: `operator delete(void* pointer, size_t size)` expects
`pointer` was returned from an invocation of `operator new` with a size
argument equal to `size`. -/
def TaskPromise.deletePrecondition (a : CoroutineAllocation) (size : Nat) : Prop :=
  a.size = size

/-- [task.promise]/19: deallocates the storage using an allocator equal to
that used to allocate it. -/
def TaskPromise.deallocatesWith (r : ReboundAllocator) (a : CoroutineAllocation)
    (deallocAllocator : AllocatorTypeId) : Prop :=
  r.allocatorEqual a.alloc deallocAllocator = true

/-- The precondition and the effects are satisfiable with the same allocator. -/
theorem TaskPromise.delete_roundtrip (r : ReboundAllocator) (al : NewAlignment)
    (alloc : AllocatorTypeId) (size : Nat) :
    TaskPromise.deletePrecondition (TaskPromise.newWith al alloc size) size ∧
      TaskPromise.deallocatesWith r (TaskPromise.newWith al alloc size) alloc := by
  refine ⟨rfl, r.allocatorEqual_refl alloc⟩

end CppStd.Exec.Part04
