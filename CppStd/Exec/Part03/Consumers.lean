import CppStd.Exec.Part03.Traits
import CppStd.Exec.Part03.Signatures
import CppStd.Exec.Part03.IntoVariant
import CppStd.Exec.Part03.RunLoop

/-!
# [exec.consumers] Sender consumers: [exec.sync.wait] `this_thread::sync_wait`
# and [exec.sync.wait.var] `this_thread::sync_wait_with_variant`

`sync_wait` blocks the current thread of execution, driving a `run_loop`,
until the sender completes; it returns the value datums in an engaged
`optional`, doesThrow on an error completion and returns a disengaged
`optional` on a stopped completion. `sync_wait_with_variant` applies
`into_variant` first and returns a variant of tuples.
-/

namespace CppStd.Exec.Part03

/-! ## [exec.sync.wait]/2: `sync-wait-env` -/

/-- [exec.sync.wait]/2: the exposition-only `sync-wait-env` holds a pointer to
the `run_loop` and answers the scheduler queries with that loop's scheduler. -/
structure SyncWaitEnv where
  /-- `loop`. -/
  loop : RunLoop
  deriving Repr

/-- The type of a `run-loop-scheduler`. -/
def runLoopSchedulerTy : Ty := .atom "run-loop-scheduler"

/-- [exec.sync.wait]/2: `query(get_scheduler)`, `query(get_start_scheduler)` and
`query(get_delegation_scheduler)` all return `loop->get_scheduler()`; every
other query is ill-formed. -/
def SyncWaitEnv.query? (_e : SyncWaitEnv) (q : QueryTag) : Option QueryResult :=
  match q with
  | .getScheduler | .getStartScheduler | .getDelegationScheduler =>
      some ⟨runLoopSchedulerTy, .atomVal⟩
  | _ => none

/-- All well-formed queries of `sync-wait-env` are `noexcept`. -/
def SyncWaitEnv.noexcept? (e : SyncWaitEnv) (q : QueryTag) : Option Bool :=
  (e.query? q).map (fun _ => true)

/-- A `sync-wait-env` is a queryable object. -/
def SyncWaitEnv.toQueryable (e : SyncWaitEnv) : Queryable where
  query? := e.query?
  noexcept? := e.noexcept?
  law := by intro q; simp [SyncWaitEnv.noexcept?]

/-- `sync-wait-env` provides the delegation scheduler, which is how the default
implementation of `sync_wait` achieves forward progress guarantee delegation
([exec.sync.wait]/10). -/
theorem SyncWaitEnv_delegation_scheduler (e : SyncWaitEnv) :
    e.toQueryable.query? .getDelegationScheduler = some ⟨runLoopSchedulerTy, .atomVal⟩ := rfl

/-! ## [exec.sync.wait]/3: result types -/

/-- [exec.sync.wait]/3: `sync-wait-result-type<Sndr>` is
`optional<value_types_of_t<Sndr, sync-wait-env, decayed-tuple, type_identity_t>>`,
which is `optional<decayed-tuple<Ts...>>` for the single value signature
`set_value_t(Ts...)`; it is ill-formed (here `none`) unless the sender has
exactly one value completion signature. -/
def syncWaitResultType (cs : CompletionSignatures) : Option Ty :=
  match valueArgLists cs with
  | [args] => some (.optional (decayedTuple args))
  | _ => none

/-- `sync-wait-result-type` is well-formed iff the sender has exactly one value
completion signature. -/
theorem syncWaitResultType_eq_none_iff (cs : CompletionSignatures) :
    syncWaitResultType cs = none ↔ (valueArgLists cs).length ≠ 1 := by
  simp only [syncWaitResultType]
  cases valueArgLists cs with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' => simp_all


/-- A `set_value_t()` sender has result type `optional<tuple<>>`. -/
example : syncWaitResultType ⟨[⟨.setValue, []⟩]⟩ = some (.optional (decayedTuple [])) := rfl

/-- A `set_value_t(int)` sender has result type `optional<tuple<int>>`. -/
example : syncWaitResultType ⟨[⟨.setValue, [.int]⟩]⟩ = some (.optional (decayedTuple [.int])) := rfl

/-- [exec.sync.wait.var]/2: `sync-wait-with-variant-result-type<Sndr>` is
`optional<value_types_of_t<Sndr, sync-wait-env>>`, i.e. an optional
`variant-or-empty` of the `decayed-tuple`s of the value signatures. -/
def syncWaitWithVariantResultType (cs : CompletionSignatures) : Option Ty :=
  some (.optional (variantOrEmpty ((valueArgLists cs).map decayedTuple)))

/-- For a sender produced by `into_variant`, whose single value signature is
`set_value_t(variant-or-empty<decayed-tuple<Ts>...>)`, the result type is an
optional variant of tuples. -/
theorem syncWaitWithVariantResultType_single {v : Ty} :
    syncWaitWithVariantResultType ⟨[⟨.setValue, [v]⟩]⟩ = some (.optional (variantOrEmpty [decayedTuple [v]])) := rfl

/-! ## [exec.sync.wait]/5: `sync-wait-state` and `sync-wait-receiver` -/

/-- [exec.sync.wait]/5: `sync-wait-state<Sndr>` holds the `run_loop`, the
captured `exception_ptr` and the result. -/
structure SyncWaitState (R : Type) where
  /-- `loop`. -/
  loop : RunLoop
  /-- `error`. -/
  error : Option Exception
  /-- `result`. -/
  result : Option R
  deriving Inhabited

/-- A completion delivered to the `sync-wait-receiver`. -/
inductive SyncWaitCompletion (R : Type) where
  /-- `set_value(args...)`: `args` are decay-copied into `result`. -/
  | value (args : R)
  /-- `set_error(e)`. -/
  | error (e : Exception)
  /-- `set_stopped()`. -/
  | stopped
  deriving Inhabited

/-- [exec.sync.wait]/6: `set_value(args...)`: `state->result.emplace(args...)`,
or `state->error = current_exception()` if that doesThrow; then
`state->loop.finish()`. -/
def SyncWaitState.setValue (st : SyncWaitState R) (doesThrow : Bool) (args : R) : SyncWaitState R :=
  { st with
    result := if doesThrow then none else some args
    error := if doesThrow then some (default : Exception) else st.error
    loop := st.loop.finish }

/-- [exec.sync.wait]/7: `set_error(err)`: `state->error = AS-EXCEPT-PTR(err)`;
then `state->loop.finish()`. -/
def SyncWaitState.setError (st : SyncWaitState R) (e : Exception) : SyncWaitState R :=
  { st with error := some e, loop := st.loop.finish }

/-- [exec.sync.wait]/8: `set_stopped()`: `state->loop.finish()`. -/
def SyncWaitState.setStopped (st : SyncWaitState R) : SyncWaitState R :=
  { st with loop := st.loop.finish }

/-- Every completion finishes the loop. -/
theorem SyncWaitState.setValue_finish (st : SyncWaitState R) (doesThrow : Bool) (args : R) :
    (st.setValue doesThrow args).loop.state = .finishing := by
  cases st.loop <;> simp [SyncWaitState.setValue, RunLoop.finish]

theorem SyncWaitState.setError_finish (st : SyncWaitState R) (e : Exception) :
    (st.setError e).loop.state = .finishing := by
  cases st.loop <;> simp [SyncWaitState.setError, RunLoop.finish]

theorem SyncWaitState.setStopped_finish (st : SyncWaitState R) :
    (st.setStopped).loop.state = .finishing := by
  cases st.loop <;> simp [SyncWaitState.setStopped, RunLoop.finish]

/-- The `sync-wait-receiver`: `get_env()` returns a `sync-wait-env` naming the
state's loop. -/
def SyncWaitReceiver.getEnv (st : SyncWaitState R) : SyncWaitEnv := ⟨st.loop⟩

/-- The outcome of `sync_wait`. -/
inductive SyncWaitOutcome (R : Type) where
  /-- `return std::move(state->result)`: an engaged optional. -/
  | engaged (args : R)
  /-- A disengaged optional. -/
  | disengaged
  /-- `rethrow_exception(std::move(state->error))`. -/
  | threw (e : Exception)
  deriving Inhabited

/-- The receiver applies the completion to the state. -/
def SyncWaitState.apply (st : SyncWaitState R) (c : SyncWaitCompletion R) (doesThrow : Bool) :
    SyncWaitState R :=
  match c with
  | .value args => st.setValue doesThrow args
  | .error e => st.setError e
  | .stopped => st.setStopped

/-- [exec.sync.wait]/9: if `sender_to<Sndr, sync-wait-receiver<Sndr>>` is
false, `sync_wait.apply_sender(sndr)` is ill-formed (`none`); otherwise it is
equivalent to constructing the state, connecting, starting, running the loop,
rethrowing any error and returning `std::move(state->result)`. -/
def syncWaitRun (senderTo : Bool) (st : SyncWaitState R) (c : SyncWaitCompletion R)
    (doesThrow : Bool) : Option (SyncWaitOutcome R) :=
  if senderTo then
    some (match st.apply c doesThrow with
      | ⟨_, some e, _⟩ => .threw e
      | ⟨_, none, some r⟩ => .engaged r
      | ⟨_, none, none⟩ => .disengaged)
  else none

/-- A value completion yields an engaged optional holding the datums. -/
theorem syncWaitRun_value (st : SyncWaitState R) (args : R) (h : st.error = none) :
    syncWaitRun true st (.value args) false = some (.engaged args) := by
  simp [syncWaitRun, SyncWaitState.apply, SyncWaitState.setValue, h]

/-- An error completion rethrows. -/
theorem syncWaitRun_error (st : SyncWaitState R) (e : Exception) :
    syncWaitRun true st (.error e) true = some (.threw e) := by
  simp [syncWaitRun, SyncWaitState.apply, SyncWaitState.setError]

/-- A stopped completion yields a disengaged optional. -/
theorem syncWaitRun_stopped (st : SyncWaitState R) (h : st.error = none) (h' : st.result = none) :
    syncWaitRun true st .stopped true = some .disengaged := by
  simp [syncWaitRun, SyncWaitState.apply, SyncWaitState.setStopped, h, h']

/-- Without `sender_to`, `sync_wait` is ill-formed. -/
theorem syncWaitRun_illFormed (st : SyncWaitState R) (c : SyncWaitCompletion R) (doesThrow : Bool) :
    syncWaitRun false st c doesThrow = none := by simp [syncWaitRun]

/-- [exec.sync.wait]/10: the behavior of `sync_wait(sndr)` is undefined unless it
blocks the current thread of execution with forward progress guarantee
delegation until the sender completes. -/
def syncWaitBehavior (blocksUntilCompletes : Bool) : BehaviorClass :=
  if blocksUntilCompletes then .defined else .undefined

/-! ## [exec.sync.wait.var] `this_thread::sync_wait_with_variant` -/

/-- [exec.sync.wait.var]/1: `Sndr` is `decltype(into_variant(sndr))`; the
expression is `apply_sender(Domain(), sync_wait_with_variant, sndr)`. -/
def syncWaitWithVariantWellFormed (T : Traits) (Sndr : Ty) : Conformance :=
  if T.senderIn Sndr (Ty.atom "sync-wait-env") then .wellFormed else .illFormed

/-- [exec.sync.wait.var]/2: the mandates: `sender_in<Sndr, sync-wait-env>`, the
result type is well-formed, and `apply_sender` has that result type. -/
def syncWaitWithVariantMandates (T : Traits) (Sndr : Ty) (cs : CompletionSignatures)
    (resultTypeMatches : Bool) : Conformance :=
  if T.senderIn Sndr (Ty.atom "sync-wait-env") && (syncWaitWithVariantResultType cs).isSome &&
      resultTypeMatches then .wellFormed else .illFormed

/-- [exec.sync.wait.var]/3: `sync_wait_with_variant.apply_sender(sndr)` is
equivalent to `if (auto opt_value = sync_wait(into_variant(sndr))) return
result_type(std::move(get<0>(*opt_value))); return result_type(nullopt);`. -/
def syncWaitWithVariantApply (o : Option (SyncWaitOutcome R)) : Option (SyncWaitOutcome R) :=
  o.map (fun o' =>
    match o' with
    | .engaged v => .engaged v
    | .disengaged => .disengaged
    | .threw e => .threw e)

theorem syncWaitWithVariantApply_engaged {R : Type} (v : R) :
    syncWaitWithVariantApply (some (.engaged v)) = some (.engaged v) := rfl

theorem syncWaitWithVariantApply_disengaged {R : Type} :
    syncWaitWithVariantApply (some (.disengaged : SyncWaitOutcome R)) = some .disengaged := rfl

theorem syncWaitWithVariantApply_threw {R : Type} (e : Exception) :
    syncWaitWithVariantApply (some (.threw e : SyncWaitOutcome R)) = some (.threw e) := rfl

theorem syncWaitWithVariantApply_illFormed {R : Type} :
    syncWaitWithVariantApply (none : Option (SyncWaitOutcome R)) = none := rfl

/-- [exec.sync.wait.var]/4: the behavior of `sync_wait_with_variant(sndr)` is
undefined unless it blocks with forward progress guarantee delegation until
the sender completes. -/
def syncWaitWithVariantBehavior (blocksUntilCompletes : Bool) : BehaviorClass :=
  if blocksUntilCompletes then .defined else .undefined

end CppStd.Exec.Part03
