import CppStd.Exec.Part03.Traits
import CppStd.Exec.Part03.Signatures
import CppStd.Exec.Part03.StopWhen
import CppStd.Exec.Part03.IntoVariant

/-!
# [exec.spawn.future] `execution::spawn_future`

`spawn_future` eagerly starts the input sender on success of associating
it with the token's async scope, and returns a sender whose operation state
consumes the eagerly computed result. The exposition-only
`spawn-future-state` is modelled as a deterministic transition system
(`SpawnFuturePhase`, `SpawnFutureEvent`, `SpawnFuturePhase.step`) whose
effects are the ones specified for `complete`, `consume`, `try-set-stopped`
and `abandon` in [exec.spawn.future]/9–[exec.spawn.future]/13.
-/

namespace CppStd.Exec.Part03

/-! ## [exec.spawn.future]/2: the customization point object -/

/-- [exec.spawn.future]/2: `spawn_future(sndr, token, env)` is ill-formed
unless `sender<Sndr>`, `scope_token<Token>` and `queryable<Env>`. -/
def spawnFutureWellFormed (T : Traits) (Sndr Token Env : Ty) : Conformance :=
  if T.sender Sndr && T.scopeToken Token && T.queryable Env then .wellFormed else .illFormed

/-! ## [exec.spawn.future]/3–5: `try-cancelable`, `spawn-future-state-base` and `variant-t` -/

/-- The actions a `spawn-future-state` performs on its surroundings. -/
inductive SpawnFutureAction where
  /-- `start(op)`. -/
  | startOp
  /-- `set_stopped(receiver(this))`. -/
  | setStoppedReceiver
  /-- Complete the registered receiver with the stored result. -/
  | completeReceiver
  /-- Complete the registered receiver with `set_stopped`. -/
  | setStoppedReceiver'
  /-- `ssource.request_stop()`. -/
  | requestStop
  /-- `destroy()` (deallocate the state). -/
  | destroy
  deriving Repr, DecidableEq, Inhabited



/-- [exec.spawn.future]/3: the exposition-only class `try-cancelable`, whose
virtual `try-cancel()` requests stop on the inner stop source and then
tries to complete the state with `set_stopped`. -/
class TryCancelable (α : Type) where
  /-- `try-cancel()`: the actions performed. -/
  tryCancel : α → List SpawnFutureAction

/-- [exec.spawn.future]/5: `as-tuple<Tag, Args...>` transforms a completion
signature `Tag(Args...)` into `decayed-tuple<Tag, Args...>`. -/
def asTupleSig (s : CompletionSignature) : Ty := asTuple s

/-- [exec.spawn.future]/5: `variant-t`. If every `Arg` of every signature is
isNothrow decay-copyable, it is `variant<monostate, tuple<set_stopped_t>, as-tuple<Sigs>...>`
with duplicates removed; otherwise `tuple<set_error_t, exception_ptr>` is an
alternative as well. -/
def variantT (nothrowAll : Bool) (sigs : List CompletionSignature) : List Ty :=
  dedup ([.monostate, decayedTuple [CompletionTag.setStopped.toTy]]
    ++ (if nothrowAll then [] else [decayedTuple [CompletionTag.setError.toTy, .exceptionPtr]])
    ++ sigs.map asTupleSig)

/-- `monostate` is always an alternative of `variant-t`. -/
theorem mem_variantT_monostate (nothrowAll : Bool) (sigs : List CompletionSignature) :
    .monostate ∈ variantT nothrowAll sigs := by
  simp [variantT, mem_dedup]

/-- `tuple<set_stopped_t>` is always an alternative of `variant-t`. -/
theorem mem_variantT_stopped (nothrowAll : Bool) (sigs : List CompletionSignature) :
    decayedTuple [CompletionTag.setStopped.toTy] ∈ variantT nothrowAll sigs := by
  simp [variantT, mem_dedup]

/-- `tuple<set_error_t, exception_ptr>` is an alternative when some argument
is not isNothrow decay-copyable. -/
theorem mem_variantT_error_of_not_nothrow {sigs : List CompletionSignature}
    (h : nothrowAll = false) :
    decayedTuple [CompletionTag.setError.toTy, .exceptionPtr] ∈ variantT nothrowAll sigs := by
  simp [variantT, mem_dedup, h]

/-- Every `as-tuple<Sigs...>` is an alternative of `variant-t`. -/
theorem mem_variantT_asTuple (nothrowAll : Bool) {sigs : List CompletionSignature}
    {s : CompletionSignature} (h : s ∈ sigs) : asTupleSig s ∈ variantT nothrowAll sigs := by
  simp only [variantT, asTupleSig, mem_dedup, List.mem_append, List.mem_map]
  exact Or.inr ⟨s, h, rfl⟩

/-- `variant-t` has no duplicate alternatives. -/
theorem variantT_nodup (nothrowAll : Bool) (sigs : List CompletionSignature) :
    (variantT nothrowAll sigs).Pairwise (· ≠ ·) := dedup_nodup _

/-! ## [exec.spawn.future]/6: `spawn-future-receiver` -/

/-- A value of `variant-t`: `monostate`, `tuple<set_stopped_t>`, an `as-tuple` of a
completion signature, or `tuple<set_error_t, exception_ptr>`. -/
inductive SpawnFutureResult where
  /-- `monostate`: no result yet. -/
  | monostate
  /-- `tuple<set_stopped_t>`. -/
  | stopped
  /-- `as-tuple<Tag, Args...>` holding the completion `c`. -/
  | completed (c : Completion)
  /-- `tuple<set_error_t, exception_ptr>` holding the current exception. -/
  | errorAsExceptPtr (e : Exception)
  deriving Inhabited

/-- [exec.spawn.future]/6: `set-complete<CPO, T...>(t...)`. It tries to
`emplace` the `decayed-tuple<CPO, T...>`; if that doesThrow and the
construction is not isNothrow, the `exception_ptr` alternative is emplaced
instead. In either case `state->complete()` is invoked. -/
def spawnFutureSetComplete (isNothrow : Bool) (doesThrow : Bool) (c : Completion) :
    SpawnFutureResult × Bool :=
  ((if doesThrow && (!isNothrow) then .errorAsExceptPtr (default : Exception) else .completed c), true)

/-- `set-complete` always invokes `complete()`. -/
theorem spawnFutureSetComplete_completes (isNothrow doesThrow : Bool) (c : Completion) :
    (spawnFutureSetComplete isNothrow doesThrow c).2 = true := by
  simp [spawnFutureSetComplete]

/-- When the construction is isNothrow, the result is the `as-tuple` of the completion. -/
theorem spawnFutureSetComplete_nothrow (doesThrow : Bool) (c : Completion)
    (h : isNothrow = true) : (spawnFutureSetComplete isNothrow doesThrow c).1 = .completed c := by
  simp [spawnFutureSetComplete, h]

/-- The `spawn-future-receiver`: `set_value`, `set_error` and `set_stopped`
all delegate to `set-complete` and then `complete()`. -/
structure SpawnFutureReceiver where
  /-- Whether every decay-copy of the signature's arguments is isNothrow. -/
  isNothrow : Bool
  /-- Whether the emplace doesThrow. -/
  doesThrow : Bool

/-- `set_value(t...)`: `set-complete<set_value_t>(t...)`. -/
def SpawnFutureReceiver.setValue (r : SpawnFutureReceiver) (c : Completion) :
    SpawnFutureResult × Bool := spawnFutureSetComplete r.isNothrow r.doesThrow c

/-- `set_error(e)`: `set-complete<set_error_t>(e)`. -/
def SpawnFutureReceiver.setError (r : SpawnFutureReceiver) (c : Completion) :
    SpawnFutureResult × Bool := spawnFutureSetComplete r.isNothrow r.doesThrow c

/-- `set_stopped()`: `set-complete<set_stopped_t>()`. -/
def SpawnFutureReceiver.setStopped (r : SpawnFutureReceiver) : SpawnFutureResult × Bool :=
  ((if r.doesThrow && !r.isNothrow then .errorAsExceptPtr (default : Exception) else .stopped), true)

/-! ## [exec.spawn.future]/7–8: `future-spawned-sender` and `spawn-future-state` -/

/-- [exec.spawn.future]/8: the constructor `spawn-future-state(alloc, sndr, token, env)`
initialises `op` with the connected `future-spawned-sender`, `assoc` with
`token.try_associate()`, and then starts `op` if the association succeeded
or completes the receiver with `set_stopped` otherwise. -/
def spawnFutureStateCtor (tryAssociate : Bool) : List SpawnFutureAction :=
  if tryAssociate then [.startOp] else [.setStoppedReceiver]

/-- When the association fails the future completes with stopped without
running the sender. -/
theorem spawnFutureStateCtor_noAssoc (tryAssociate : Bool) (h : tryAssociate = false) :
    spawnFutureStateCtor tryAssociate = [.setStoppedReceiver] := by
  simp [spawnFutureStateCtor, h]

/-- [exec.spawn.future]/8: `future-spawned-sender<Sender, Env>` is
`decltype(write_env(stop-when(declval<Sender>(), declval<stoken-t>()), declval<Env>()))`,
i.e. the sender fused with the stop source's token and run in `Env`. -/
def futureSpawnedSender (writeEnv : Ty → Ty → Ty) (stopWhenTy : Ty → Ty → Ty) (Sndr stoken Env : Ty) : Ty :=
  writeEnv (stopWhenTy Sndr stoken) Env

/-- [exec.spawn.future]/9: the phases of a `spawn-future-state` as observed by
the atomic operations `complete`, `consume`, `try-set-stopped` and `abandon`. -/
inductive SpawnFuturePhase (R : Type) where
  /-- Constructed; nothing has happened yet. -/
  | pending
  /-- `consume(rcvr)` happened before any completion: `rcvr` is registered. -/
  | registered (rcvr : R)
  /-- `complete()` happened with no receiver registered: `result` holds. -/
  | completed (result : SpawnFutureResult)
  /-- `try-set-stopped()` completed a registered receiver and destroyed the state. -/
  | stopped
  /-- `destroy()` was invoked after a completion; the last result is kept for
  the "otherwise" branches. -/
  | destroyed (result : SpawnFutureResult)
  deriving Inhabited

/-- The atomic operations of [exec.spawn.future]/10–[exec.spawn.future]/13. -/
inductive SpawnFutureEvent (R : Type) where
  /-- `complete()`. -/
  | complete (result : SpawnFutureResult)
  /-- `consume(rcvr)`. -/
  | consume (rcvr : R)
  /-- `try-set-stopped()`. -/
  | trySetStopped
  /-- `abandon()`. -/
  | abandon
  deriving Inhabited

/-- The effects of the four atomic operations, as a step function on the
phase. Each operation is `noexcept` and, by [exec.spawn.future]/9, behaves as
an atomic operation: the phase is a single value and the step function is
total and deterministic. -/
def SpawnFuturePhase.step : SpawnFuturePhase R → SpawnFutureEvent R → SpawnFuturePhase R × List SpawnFutureAction
  | .pending, .complete r => (.completed r, [])
  | .pending, .consume rcvr => (.registered rcvr, [])
  | .pending, .trySetStopped => (.pending, [])
  | .pending, .abandon => (.pending, [.requestStop])
  | .registered _rcvr, .complete r => (.destroyed r, [.completeReceiver, .destroy])
  | .registered _rcvr, .consume rcvr => (.registered rcvr, [])
  | .registered _rcvr, .trySetStopped => (.stopped, [.setStoppedReceiver', .destroy])
  | .registered rcvr, .abandon => (.registered rcvr, [.requestStop])
  | .completed r, .complete _ => (.destroyed r, [.destroy])
  | .completed r, .consume _rcvr => (.destroyed r, [.completeReceiver, .destroy])
  | .completed r, .trySetStopped => (.completed r, [])
  | .completed r, .abandon => (.destroyed r, [.destroy])
  | .stopped, _ => (.stopped, [])
  | .destroyed r, _ => (.destroyed r, [])

/-- [exec.spawn.future]/10: `complete` before `consume` has no effects. -/
theorem SpawnFuturePhase.complete_first_no_effects {R : Type} (r : SpawnFutureResult) :
    (SpawnFuturePhase.pending (R := R)).step (.complete r) = (.completed r, []) := rfl

/-- [exec.spawn.future]/11: `consume` before `complete` registers the receiver. -/
theorem SpawnFuturePhase.consume_first_registers {R : Type} (rcvr : R) :
    (SpawnFuturePhase.pending (R := R)).step (.consume rcvr) = (.registered rcvr, []) := rfl

/-- [exec.spawn.future]/10: `complete` after a registered `consume` deregisters
and completes the receiver as if by `consume(rcvr)`, then destroys. -/
theorem SpawnFuturePhase.complete_after_consume {R : Type} (rcvr : R) (r : SpawnFutureResult) :
    ((SpawnFuturePhase.pending (R := R)).step (.consume rcvr)).1.step (.complete r) =
      (.destroyed r, [.completeReceiver, .destroy]) := rfl

/-- [exec.spawn.future]/11: `consume` after `complete` completes the receiver
from `result` and destroys. -/
theorem SpawnFuturePhase.consume_after_complete {R : Type} (rcvr : R) (r : SpawnFutureResult) :
    ((SpawnFuturePhase.pending (R := R)).step (.complete r)).1.step (.consume rcvr) =
      (.destroyed r, [.completeReceiver, .destroy]) := rfl

/-- [exec.spawn.future]/12: `try-set-stopped` after `consume` completes the
registered receiver with `set_stopped` and destroys. -/
theorem SpawnFuturePhase.trySetStopped_after_consume {R : Type} (rcvr : R) :
    ((SpawnFuturePhase.pending (R := R)).step (.consume rcvr)).1.step .trySetStopped =
      (.stopped, [.setStoppedReceiver', .destroy]) := rfl

/-- [exec.spawn.future]/11: `consume` after `try-set-stopped` completes the
receiver with `set_stopped`. -/
theorem SpawnFuturePhase.consume_after_stopped {R : Type} (rcvr : R) :
    (SpawnFuturePhase.stopped (R := R)).step (.consume rcvr) = (.stopped, []) := rfl

/-- [exec.spawn.future]/13: `abandon` before `complete` requests stop. -/
theorem SpawnFuturePhase.abandon_first_requests_stop {R : Type} :
    (SpawnFuturePhase.pending (R := R)).step .abandon = (.pending, [.requestStop]) := rfl

/-- [exec.spawn.future]/13: `abandon` after `complete` destroys. -/
theorem SpawnFuturePhase.abandon_after_complete {R : Type} (r : SpawnFutureResult) :
    ((SpawnFuturePhase.pending (R := R)).step (.complete r)).1.step .abandon =
      (.destroyed r, [.destroy]) := rfl

/-- [exec.spawn.future]/12: `try-set-stopped` without a registered receiver has
no effects. -/
theorem SpawnFuturePhase.trySetStopped_no_receiver {R : Type} :
    (SpawnFuturePhase.pending (R := R)).step .trySetStopped = (.pending, []) := rfl

/-- The `try-cancel()` override ([exec.spawn.future]/8): `ssource.request_stop()`
followed by `try-set-stopped()`. -/
instance (R : Type) : TryCancelable (SpawnFuturePhase R × Bool) where
  tryCancel := fun p => [.requestStop] ++ (p.1.step .trySetStopped).2

/-- `try-cancel()` on a state with a registered receiver completes it with
`set_stopped`. -/
theorem tryCancel_registered {R : Type} (rcvr : R) :
    TryCancelable.tryCancel ((SpawnFuturePhase.registered rcvr (R := R), true)) =
      [.requestStop, .setStoppedReceiver', .destroy] := rfl

/-! ## [exec.spawn.future]/14–16: `impls-for<spawn_future_t>` -/

/-- [exec.spawn.future]/14: `impls-for<spawn_future_t>::start` is
`[](auto& state, auto&) noexcept { state.run(); }`. -/
def spawnFutureStart (run : α → List SpawnFutureAction) (state : α) : List SpawnFutureAction := run state

/-- [exec.spawn.future]/15: `impls-for<spawn_future_t>::get-state` returns
`future-operation<state_ptr, Rcvr>(std::move(data), std::move(rcvr))`. -/
structure FutureOperation (StatePtr Rcvr : Type) where
  /-- The `spawn-future-state` pointer held by the sender. -/
  state : StatePtr
  /-- The receiver of the spawned future. -/
  rcvr : Rcvr

/-- `get-state` ([exec.spawn.future]/15). -/
def spawnFutureGetState (data : StatePtr) (rcvr : Rcvr) : FutureOperation StatePtr Rcvr :=
  ⟨data, rcvr⟩

/-! ## [exec.spawn.future]/17–19: the effects of `spawn_future(sndr, token, env)` -/

/-- The three cases for selecting `alloc` and `senv` ([exec.spawn.future]/17,
and identically for `spawn`). -/
inductive AllocChoice where
  /-- `get_allocator(env)` is well-formed: `alloc` is its result, `senv` is `env`. -/
  | fromEnv
  /-- Otherwise, if `get_allocator(get_env(new_sender))` is well-formed: `alloc`
  is its result and `senv` is `JOIN-ENV(prop(get_allocator, alloc), env)`. -/
  | fromSenderEnv
  /-- Otherwise `alloc` is `allocator<void>()` and `senv` is `env`. -/
  | defaultAlloc
  deriving Repr, DecidableEq, Inhabited

/-- Selection of the allocator source. -/
def allocChoice (envHasAlloc senderHasAlloc : Bool) : AllocChoice :=
  if envHasAlloc then .fromEnv else if senderHasAlloc then .fromSenderEnv else .defaultAlloc

theorem allocChoice_env (senderHasAlloc : Bool) : allocChoice true senderHasAlloc = .fromEnv := by
  simp [allocChoice]

theorem allocChoice_sender (senderHasAlloc : Bool) : allocChoice false senderHasAlloc =
    if senderHasAlloc then .fromSenderEnv else .defaultAlloc := by
  simp [allocChoice]

/-- [exec.spawn.future]/18: `spawn_future(sndr, token, env)` allocates and
constructs a `spawn-future-state` from `alloc`, `token.wrap(sndr)`, `token`
and `senv`, wraps it in a `unique_ptr` whose deleter invokes `abandon()`, and
returns `make-sender(spawn_future, std::move(u))`. -/
structure SpawnFutureSender where
  /-- The `unique_ptr` to the state. -/
  state : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `u.get_deleter()(u.release())` is equivalent to `u.release()->abandon()`. -/
def spawnFutureUniquePtrDeleter (_u : SpawnFutureSender) (phase : SpawnFuturePhase R) :
    SpawnFuturePhase R × List SpawnFutureAction := phase.step .abandon

/-- The returned sender is a `basic-sender` with tag `spawn_future_t`. -/
def spawnFutureMakeSender (u : SpawnFutureSender) : BasicSender :=
  BasicSender.mk .spawnFuture (.atom s!"unique_ptr<spawn-future-state#{u.state}>") []

/-- `spawn_future(sndr, token)`: the two-argument form. -/
def spawnFutureWellFormed2 (T : Traits) (Sndr Token : Ty) : Conformance :=
  spawnFutureWellFormed T Sndr Token (.atom "env<>")

/-- [exec.spawn.future]/19: `spawn_future(sndr, token)` is expression-equivalent
to `spawn_future(sndr, token, execution::env<>())`. -/
theorem spawnFuture_default_env (T : Traits) (Sndr Token : Ty) :
    spawnFutureWellFormed2 T Sndr Token = spawnFutureWellFormed T Sndr Token (.atom "env<>") := rfl

end CppStd.Exec.Part03
