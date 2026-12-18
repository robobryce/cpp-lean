import CppStd.Core

/-!
# Vocabulary shared by the units [exec.coro.util]–[exec.parschedrepl.psb]

Everything the execution library clauses in this unit talk about — completion
signatures, completion operations, coroutine handles, stop tokens, queries and
environments — is owned by other subclauses of the draft that are not in
`CppStd.Core`. Minimal local definitions live here; each docstring names the
owning subclause.
-/

namespace CppStd.Exec.Part04

/-! ## Completion signatures and completion operations ([exec.async.ops]) -/

/-- A completion signature ([exec.async.ops], [exec.snd.queries]):
`set_value_t(V)` (`some v`), `set_value_t()` (`none`), `set_error_t(E)` or
`set_stopped_t()`. -/
inductive CompSig (V E : Type) where
  /-- `set_value_t()` (`none`) or `set_value_t(V)` (`some v`). -/
  | value (vs : Option V)
  /-- `set_error_t(E)`. -/
  | error (e : E)
  /-- `set_stopped_t()`. -/
  | stopped
  deriving Repr, DecidableEq

/-- `execution::completion_signatures<...>`: a set of completion signatures. -/
abbrev CompletionSignatures (V E : Type) := List (CompSig V E)

/-- A completion operation invoked on a receiver ([exec.async.ops],
[exec.rcvr]): `set_value(rcvr, vs...)`, `set_error(rcvr, e)`,
`set_stopped(rcvr)`. -/
inductive Completion (V E : Type) where
  /-- `set_value(rcvr)` (`none`) or `set_value(rcvr, v)` (`some v`). -/
  | value (vs : Option V)
  /-- `set_error(rcvr, e)`. -/
  | error (e : E)
  /-- `set_stopped(rcvr)`. -/
  | stopped
  deriving Repr, DecidableEq

/-- The signature of a completion operation. -/
def Completion.sig : Completion V E → CompSig V E
  | .value v => .value v
  | .error e => .error e
  | .stopped => .stopped

/-- `completion_signatures<set_value_t()>`. -/
def setValueSig (V E : Type) : CompletionSignatures V E := [.value none]

/-- `completion_signatures<set_value_t(), set_stopped_t()>`. -/
def setValueStoppedSigs (V E : Type) : CompletionSignatures V E :=
  [.value none, .stopped]

/-- A completion whose signature is one of `setValueStoppedSigs` is a value
completion without datums or a stopped completion. -/
theorem mem_setValueStoppedSigs {c : Completion V E}
    (h : c.sig ∈ setValueStoppedSigs V E) :
    c = .value none ∨ c = .stopped := by
  cases c with
  | value v => cases v <;> simp [Completion.sig, setValueStoppedSigs] at h <;>
      simp_all
  | error e => simp [Completion.sig, setValueStoppedSigs] at h
  | stopped => right; rfl

/-! ## Coroutine handles ([dcl.fct.def.coroutine]) -/

/-- `coroutine_handle<Promise>` ([dcl.fct.def.coroutine]/7): a handle refers
to a coroutine state by address and gives access to the promise object. A
default-constructed handle has address `0`, so `bool(h)` is `h.address != 0`
and `from_promise(p)` yields a handle whose promise is `p`. -/
structure CoroutineHandle (P : Type) where
  /-- `address()`. -/
  address : Nat
  /-- `promise()`. -/
  promise : P
  deriving Repr

instance [Inhabited P] : Inhabited (CoroutineHandle P) := ⟨⟨0, default⟩⟩

/-- `bool(h)`: whether `h` refers to a coroutine state. -/
def CoroutineHandle.bool (h : CoroutineHandle P) : Bool := h.address != 0

/-- `coroutine_handle<>`: a handle whose promise type is erased. -/
structure AnyCoroutineHandle where
  /-- `address()`. -/
  address : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Conversion `coroutine_handle<Promise>` → `coroutine_handle<>`. -/
def CoroutineHandle.toAny (h : CoroutineHandle P) : AnyCoroutineHandle :=
  ⟨h.address⟩

/-- `coroutine_handle<Promise>::from_address(p)`: reinterprets an erased address.
`none` if the address is null. -/
def AnyCoroutineHandle.fromAddress? [Inhabited P] (h : AnyCoroutineHandle) :
    Option (CoroutineHandle P) :=
  if h.address = 0 then none else some ⟨h.address, default⟩

theorem CoroutineHandle.toAny_fromAddress [Inhabited P] (h : CoroutineHandle P)
    (hn : h.address ≠ 0) : ((h.toAny.fromAddress? (P := P)).map (·.address)) = some h.address := by
  simp only [AnyCoroutineHandle.fromAddress?, CoroutineHandle.toAny, hn]
  rfl

/-! ## Stop tokens and stop sources ([thread.stoptoken], [thread.stopsource]) -/

/-- `std::stop_token`: `stop_requested()` and `stop_possible()`. -/
structure StopToken where
  stopRequested : Bool
  stopPossible : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `std::stop_source` (here `inplace_stop_source`): owns a stop state that
`request_stop()` flips and `get_token()` reads. -/
structure StopSource where
  /-- Whether stop has been requested. -/
  stopped : Bool
  /-- Whether stop is possible (whether a token's `stop_possible()` is
  `true`); an `inplace_stop_source`'s own token reports `true`. -/
  possible : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- `s.get_token()`: a token reporting `s`'s stop state. -/
def StopSource.getToken : StopSource → StopToken
  | ⟨st, p⟩ => ⟨st, p⟩

/-- `s.request_stop()`: sets the stop state; idempotent. -/
def StopSource.requestStop : StopSource → StopSource
  | ⟨_, p⟩ => ⟨true, p⟩

theorem StopSource.requestStop_idempotent (s : StopSource) :
    s.requestStop.requestStop = s.requestStop := by cases s <;> rfl

theorem StopSource.requestStop_getToken (s : StopSource) :
    s.requestStop.getToken.stopRequested = true := by cases s <;> rfl

/-- A stop source whose token reports exactly what `t` reports. -/
def StopSource.mirroring (t : StopToken) : StopSource := ⟨t.stopRequested, t.stopPossible⟩

theorem StopSource.mirroring_getToken (t : StopToken) :
    (StopSource.mirroring t).getToken = t := by cases t <;> rfl

/-! ## Queries and environments ([exec.queryable], [exec.env]) -/

/-- A query object: `get_stop_token`, `get_allocator`, `get_start_scheduler`,
`get_completion_scheduler<set_value_t>`, ... identified by name. -/
structure Query where
  /-- Spelling of the query object. -/
  name : String
  /-- `forwarding_query(q)`: whether the query is forwarded through senders
  and adaptors ([exec.queryable]). -/
  forwarding : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `get_stop_token`. -/
def Query.getStopToken : Query := ⟨"get_stop_token", false⟩
/-- `get_allocator`. -/
def Query.getAllocator : Query := ⟨"get_allocator", true⟩
/-- `get_start_scheduler`. -/
def Query.getStartScheduler : Query := ⟨"get_start_scheduler", false⟩
/-- `get_scheduler_allocator`. -/
def Query.getSchedulerAllocator : Query := ⟨"get_scheduler_allocator", false⟩
/-- `get_completion_scheduler<set_value_t>`. -/
def Query.getCompletionScheduler : Query := ⟨"get_completion_scheduler<set_value_t>", false⟩
/-- `get_await_completion_adaptor`. -/
def Query.getAwaitCompletionAdaptor : Query := ⟨"get_await_completion_adaptor", false⟩

/-- An environment: `get_env(rcvr).query(q, as...)` answers queries. An
answer is a value of one abstract type, keyed by query. -/
structure Env (R : Type) where
  /-- Answers of the environment. -/
  table : List (Query × R)
  deriving Repr, DecidableEq, Inhabited

/-- `env.query(q, as...)`: `none` if the query is not well-formed on `env`. -/
def Env.query [BEq R] (env : Env R) (q : Query) : Option R :=
  (env.table.filter fun p => p.1.name == q.name).head?.map (·.2)

/-- `env<>`: the empty environment answers nothing. -/
def Env.empty : Env R := ⟨[]⟩

@[simp] theorem Env.query_empty (R : Type) [BEq R] (q : Query) :
    (Env.empty : Env R).query q = none := by
  simp [Env.empty, Env.query]

/-! ## Senders, receivers, schedulers: abstract vocabulary -/

/-- Abstract receiver ([exec.rcvr], [exec.snd.queries] `env_of_t`): a value of
some type together with its environment. -/
structure Receiver (Rcvr R : Type) where
  /-- The receiver object. -/
  self : Rcvr
  /-- `get_env(rcvr)`. -/
  env : Env R
  deriving Repr

/-- A scheduler ([exec.sched]): `schedule(sch)` yields a sender, which is
identified here by its completion signatures and the scheduler it completes
on; `query` answers the scheduler's queries. -/
structure Scheduler (R : Type) where
  /-- Identity of the execution resource: two schedulers compare equal iff
  they refer to the same resource. -/
  resource : Nat
  /-- `sch.query(q, args...)`. -/
  env : Env R
  deriving Repr

instance [DecidableEq R] : DecidableEq (Scheduler R) := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [Scheduler.mk.injEq]
  infer_instance

/-- `get_forward_progress_guarantee(sch)` ([exec.sched.general]/4). -/
inductive ForwardProgressGuarantee where
  /-- `forward_progress_guarantee::parallel`. -/
  | parallel
  /-- `forward_progress_guarantee::weak`. -/
  | weak
  /-- `forward_progress_guarantee::none`. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- An execution policy ([execpol.general]). -/
inductive ExecutionPolicy where
  /-- `parallel_policy` (possibly const-qualified). -/
  | parallel
  /-- `parallel_unsequenced_policy` (possibly const-qualified). -/
  | parallelUnsequenced
  /-- `sequenced_policy` (possibly const-qualified). -/
  | sequenced
  /-- An implementation-defined execution policy, indexed by an
  implementation-chosen identifier. -/
  | ext (id : Nat)
  deriving Repr, DecidableEq, Inhabited

end CppStd.Exec.Part04
