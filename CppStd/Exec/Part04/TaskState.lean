import CppStd.Exec.Part04.Task

/-!
# [task.state] Class template `task::state<Rcvr>`
-/

namespace CppStd.Exec.Part04

/-! ### The state ([task.state]/1) -/

/-- `task<T, Environment>::state<Rcvr>` ([task.state]/1): the operation state
produced by `task::connect`. It owns the coroutine handle, a copy of the
receiver, an optional stop source, the coroutine's own environment, the
`Environment` object, the result datum (if `T` is not `void`) and a captured
error. -/
structure TaskState (T OwnEnv EnvT P Rcvr : Type) where
  /-- `handle`. -/
  handle : CoroutineHandle P
  /-- `rcvr`: `remove_cvref_t<Rcvr>`. -/
  rcvr : Rcvr
  /-- `source`: `optional<stop_source_type>`. -/
  source : Option StopSource
  /-- `own-env`. -/
  ownEnv : OwnEnv
  /-- `environment`: the `Environment` object. -/
  environment : EnvT
  /-- `result`: `optional<T>`, present only if `T` is not `void`. -/
  result : Option T
  /-- `error`: `exception_ptr`. -/
  error : Option ExceptionPtr
  deriving Repr

/-- `own-env-t` ([task.state]/1): `Environment::template env_type<decltype(get_env(declval<Rcvr>()))>`
if that qualified-id is valid and denotes a type, `env<>` otherwise. -/
inductive OwnEnvKind where
  /-- `Environment::template env_type<...>`. -/
  | fromEnvironment
  /-- `env<>`. -/
  | envEmpty
  deriving Repr, DecidableEq, Inhabited

/-- The choice of `own-env-t`. -/
def ownEnvKind (envTypeValid : Bool) : OwnEnvKind :=
  if envTypeValid then .fromEnvironment else .envEmpty

theorem ownEnvKind_valid (envTypeValid : Bool) (h : envTypeValid = true) :
    ownEnvKind envTypeValid = .fromEnvironment := by simp [ownEnvKind, h]

/-! ### Constructor ([task.state]/2) -/

/-- `state(coroutine_handle<promise_type> h, R&& rr)` ([task.state]/2):
`handle` is `std::move(h)`, `rcvr` is `std::forward<R>(rr)`, `own-env` is
`own-env-t(get_env(rcvr))` if valid and `own-env-t()` otherwise (ill-formed
if neither is valid), and `environment` is `Environment(own-env)` if valid,
else `Environment(get_env(rcvr))` if valid, else `Environment()` (ill-formed
if none is valid). `none` models "the program is ill-formed". -/
def TaskState.construct (h : CoroutineHandle P) (rr : Rcvr)
    (ownEnvFromRcvr ownEnvDefault : Option OwnEnv)
    (envFromOwnEnv : OwnEnv → Option EnvT) (envFromRcvr envDefault : Option EnvT) :
    Option (TaskState T OwnEnv EnvT P Rcvr) :=
  match ownEnvFromRcvr <|> ownEnvDefault with
  | none => none
  | some oe =>
    match envFromOwnEnv oe <|> envFromRcvr <|> envDefault with
    | none => none
    | some e => some ⟨h, rr, none, oe, e, none, none⟩

/-- `handle` is initialized with `h` whenever construction succeeds. -/
theorem TaskState.construct_handle (h : CoroutineHandle P) (rr : Rcvr)
    (oe oe' : Option OwnEnv) (f : OwnEnv → Option EnvT) (e e' : Option EnvT)
    (st : TaskState T OwnEnv EnvT P Rcvr)
    (ok : TaskState.construct h rr oe oe' f e e' = some st) : st.handle = h := by
  simp only [TaskState.construct] at ok
  cases hx : (oe <|> oe') with
  | none => simp [hx] at ok
  | some x =>
    simp only [hx] at ok
    cases hy : (f x <|> e <|> e') with
    | none => simp only [hy] at ok; simp at ok
    | some y => simp only [hy] at ok; cases ok; rfl

/-- If neither `own-env-t(get_env(rcvr))` nor `own-env-t()` is valid the
program is ill-formed. -/
theorem TaskState.construct_no_ownEnv (h : CoroutineHandle P) (rr : Rcvr)
    (f : OwnEnv → Option EnvT) (e e' : Option EnvT) :
    TaskState.construct (T := T) h rr none none f e e' = none := by
  simp [TaskState.construct]

/-- If no `Environment` constructor expression is valid the program is
ill-formed, even when `own-env` is valid. -/
theorem TaskState.construct_no_environment (h : CoroutineHandle P) (rr : Rcvr)
    (oe oe' : Option OwnEnv) (x : OwnEnv) (hx : (oe <|> oe') = some x)
    (f : OwnEnv → Option EnvT) (hf : f x = none) :
    TaskState.construct (T := T) h rr oe oe' f none none = none := by
  simp [TaskState.construct, hx, hf]

/-- When `Environment(own-env)` is valid it is used. -/
theorem TaskState.construct_env_from_ownEnv (h : CoroutineHandle P) (rr : Rcvr)
    (oe oe' : Option OwnEnv) (x : OwnEnv) (hx : (oe <|> oe') = some x)
    (f : OwnEnv → Option EnvT) (env : EnvT) (hf : f x = some env) (e e' : Option EnvT) :
    (TaskState.construct (T := T) h rr oe oe' f e e').map (·.environment) = some env := by
  simp [TaskState.construct, hx, hf]

/-- Otherwise `Environment(get_env(rcvr))` when valid. -/
theorem TaskState.construct_env_from_rcvr (h : CoroutineHandle P) (rr : Rcvr)
    (oe oe' : Option OwnEnv) (x : OwnEnv) (hx : (oe <|> oe') = some x)
    (f : OwnEnv → Option EnvT) (hf : f x = none) (env : EnvT) (e : Option EnvT)
    (he : e = some env) (e' : Option EnvT) :
    (TaskState.construct (T := T) h rr oe oe' f e e').map (·.environment) = some env := by
  simp [TaskState.construct, hx, hf, he]

/-- The fresh state has no stop source, result or error. -/
theorem TaskState.construct_fresh {h : CoroutineHandle P} {rr : Rcvr}
    {oe oe' : Option OwnEnv} {x : OwnEnv} {hx : (oe <|> oe') = some x}
    {f : OwnEnv → Option EnvT} {env : EnvT} {hf : f x = some env} {e e' : Option EnvT} :
    TaskState.construct (T := T) h rr oe oe' f e e' =
      some ⟨h, rr, none, x, env, none, none⟩ := by
  simp [TaskState.construct, hx, hf]

/-! ### Destructor ([task.state]/3) -/

/-- `~state()`: `if (handle) handle.destroy();`. -/
def TaskState.destroyEvents (st : TaskState T OwnEnv EnvT P Rcvr) : List (CoroutineHandle P) :=
  if st.handle.bool then [st.handle] else []

theorem TaskState.destroyEvents_bool (st : TaskState T OwnEnv EnvT P Rcvr)
    (h : st.handle.bool = true) : st.destroyEvents = [st.handle] := by
  simp [TaskState.destroyEvents, h]

theorem TaskState.destroyEvents_null (st : TaskState T OwnEnv EnvT P Rcvr)
    (h : st.handle.bool = false) : st.destroyEvents = [] := by
  simp [TaskState.destroyEvents, h]

/-! ### `start()` ([task.state]/4-6) -/

/-- The cascade of expressions that may initialize `SCHED(prom)`
([task.state]/4), in order; `none` = the expression is invalid. -/
structure StartSchedulerChoice (R : Type) where
  /-- `get_start_scheduler(ev)` when `same_as<start_scheduler_type, remove_cvref_t<decltype(get_start_scheduler(ev))>>`. -/
  sameType : Option (Scheduler R)
  /-- `start_scheduler_type(get_start_scheduler(ev), get_scheduler_allocator(ev))`. -/
  withAllocator : Option (Scheduler R)
  /-- `start_scheduler_type(get_start_scheduler(ev))`. -/
  fromEnv : Option (Scheduler R)
  /-- `start_scheduler_type(get_scheduler_allocator(ev))`. -/
  fromAllocator : Option (Scheduler R)
  /-- `start_scheduler_type()`. -/
  defaulted : Option (Scheduler R)
  deriving Repr

/-- The candidates in the draft's order. -/
def StartSchedulerChoice.candidates (c : StartSchedulerChoice R) :
    List (Option (Scheduler R)) :=
  [c.sameType, c.withAllocator, c.fromEnv, c.fromAllocator, c.defaulted]

/-- The first valid expression wins; if none is valid the program is
ill-formed (`none`). -/
def StartSchedulerChoice.select (c : StartSchedulerChoice R) : Option (Scheduler R) :=
  c.sameType <|> c.withAllocator <|> c.fromEnv <|> c.fromAllocator <|> c.defaulted

theorem StartSchedulerChoice.select_sameType (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.sameType = some s) : c.select = some s := by simp [select, h]

theorem StartSchedulerChoice.select_withAllocator (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.withAllocator = some s) (h0 : c.sameType = none) : c.select = some s := by
  simp [select, h, h0]

theorem StartSchedulerChoice.select_fromEnv (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.fromEnv = some s) (h0 : c.sameType = none) (h1 : c.withAllocator = none) :
    c.select = some s := by simp [select, h, h0, h1]

theorem StartSchedulerChoice.select_fromAllocator (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.fromAllocator = some s) (h0 : c.sameType = none) (h1 : c.withAllocator = none)
    (h2 : c.fromEnv = none) : c.select = some s := by simp [select, h, h0, h1, h2]

theorem StartSchedulerChoice.select_defaulted (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.defaulted = some s) (h0 : c.sameType = none) (h1 : c.withAllocator = none)
    (h2 : c.fromEnv = none) (h3 : c.fromAllocator = none) : c.select = some s := by
  simp [select, h, h0, h1, h2, h3]

/-- No valid expression: the program is ill-formed. -/
theorem StartSchedulerChoice.select_none (c : StartSchedulerChoice R)
    (h0 : c.sameType = none) (h1 : c.withAllocator = none) (h2 : c.fromEnv = none)
    (h3 : c.fromAllocator = none) (h4 : c.defaulted = none) : c.select = none := by
  simp [select, h0, h1, h2, h3, h4]

/-- The selection is the first `some` in the candidate list. -/
theorem StartSchedulerChoice.select_eq_first_some (c : StartSchedulerChoice R) :
    c.select = (c.candidates.find? (·.isSome)).bind id := by
  cases c with
  | mk a b d e f =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
      simp [select, candidates, List.find?_cons]

/-- The selected scheduler is one of the candidates. -/
theorem StartSchedulerChoice.select_mem (c : StartSchedulerChoice R) (s : Scheduler R)
    (h : c.select = some s) : some s ∈ c.candidates := by
  cases c with
  | mk a b d e f =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
      simp_all [select, candidates]

/-- Nothing is selected iff every candidate is invalid. -/
theorem StartSchedulerChoice.select_isNone_iff (c : StartSchedulerChoice R) :
    c.select = none ↔ c.candidates.all (·.isNone) = true := by
  cases c with
  | mk a b d e f =>
    cases a <;> cases b <;> cases d <;> cases e <;> cases f <;>
      simp [select, candidates]

/-- Events of `start()` ([task.state]/4-5): the associations `STATE(prom)`,
`RCVR(prom)`, `SCHED(prom)` are made and then `handle.resume()` is invoked. -/
inductive TaskStateStartEvent (P R : Type) where
  /-- `STATE(prom) = *this`. -/
  | associateState
  /-- `RCVR(prom) = rcvr`. -/
  | associateReceiver
  /-- `SCHED(prom)` initialized with the selected scheduler. -/
  | associateScheduler (s : Scheduler R)
  /-- `handle.resume()`. -/
  | resume (h : CoroutineHandle P)
  deriving Repr

/-- Effects of `start()`: nothing happens if no `SCHED(prom)` expression is
valid (the program is ill-formed). -/
def TaskState.startEvents (c : StartSchedulerChoice R) (st : TaskState T OwnEnv EnvT P Rcvr) :
    Option (List (TaskStateStartEvent P R)) :=
  c.select.map fun s =>
    [.associateState, .associateReceiver, .associateScheduler s, .resume st.handle]

/-- The last event is the resumption of the state's handle. -/
theorem TaskState.startEvents_resume (c : StartSchedulerChoice R) (st : TaskState T OwnEnv EnvT P Rcvr)
    (s : Scheduler R) (h : c.select = some s) :
    TaskState.startEvents c st = some [.associateState, .associateReceiver, .associateScheduler s, .resume st.handle] := by
  simp [TaskState.startEvents, h]

/-- [task.state]/6 (remarks): the results of `get_start_scheduler(get_env(rcvr))`
and `get_scheduler_allocator(get_env(rcvr))` shall remain valid for the
duration of the asynchronous operation. -/
structure StartSchedulerLifetime (R : Type) where
  /-- The selected scheduler's lifetime requirement. -/
  remainsValid : Prop

/-! ### `get-stop-token()` ([task.state]/7) -/

/-- `get-stop-token()` ([task.state]/7): if the receiver's token has the same
type as `stop_source_type::get_token()`'s result, return
`get_stop_token(get_env(rcvr))`; otherwise, if `source` has no value,
initialize it so that its `stop_requested()` and `stop_possible()` agree
with the receiver's token; finally return `source->get_token()`. -/
def TaskState.getStopToken (sameAs : Bool) (rcvrToken : StopToken)
    (st : TaskState T OwnEnv EnvT P Rcvr) : StopToken × TaskState T OwnEnv EnvT P Rcvr :=
  if sameAs then
    (rcvrToken, st)
  else
    match st.source with
    | some s => (s.getToken, st)
    | none => ((StopSource.mirroring rcvrToken).getToken,
        { st with source := some (StopSource.mirroring rcvrToken) })

theorem TaskState.getStopToken_same (rcvrToken : StopToken) (st : TaskState T OwnEnv EnvT P Rcvr) :
    TaskState.getStopToken true rcvrToken st = (rcvrToken, st) := by
  simp [TaskState.getStopToken]

/-- When the source is lazily created it mirrors the receiver's token. -/
theorem TaskState.getStopToken_fresh (rcvrToken : StopToken) (st : TaskState T OwnEnv EnvT P Rcvr)
    (h : st.source = none) :
    TaskState.getStopToken false rcvrToken st = (rcvrToken, { st with source := some (StopSource.mirroring rcvrToken) }) := by
  simp [TaskState.getStopToken, h, StopSource.mirroring_getToken]

/-- Once created, the source is reused: the receiver's current token no longer
matters. -/
theorem TaskState.getStopToken_reuse (rcvrToken rcvrToken' : StopToken)
    (st : TaskState T OwnEnv EnvT P Rcvr) (s : StopSource)
    (h : st.source = some s) :
    TaskState.getStopToken false rcvrToken st = TaskState.getStopToken false rcvrToken' st ∧
      (TaskState.getStopToken false rcvrToken st).1 = s.getToken := by
  simp [TaskState.getStopToken, h]

/-- In every case a token is returned and the state keeps its handle. -/
theorem TaskState.getStopToken_handle (sameAs : Bool) (rcvrToken : StopToken)
    (st : TaskState T OwnEnv EnvT P Rcvr) :
    (TaskState.getStopToken sameAs rcvrToken st).2.handle = st.handle := by
  simp only [TaskState.getStopToken]
  split <;> cases st.source <;> simp_all

end CppStd.Exec.Part04
