import CppStd.Exec.Part03.Traits
import CppStd.Exec.Part03.Signatures
import CppStd.Exec.Part03.SpawnFuture

/-!
# [exec.spawn] `execution::spawn`

`spawn` eagerly starts the input sender on success of associating it with
the token's async scope; its state is destroyed when the sender completes.
-/

namespace CppStd.Exec.Part03

/-- [exec.spawn]/2: `spawn(sndr, token, env)` is ill-formed unless
`sender<Sndr>`, `scope_token<Token>` and `queryable<Env>`. -/
def spawnWellFormed (T : Traits) (Sndr Token Env : Ty) : Conformance :=
  if T.sender Sndr && T.scopeToken Token && T.queryable Env then .wellFormed else .illFormed

/-- The actions a `spawn-state` performs. -/
inductive SpawnAction where
  /-- `start(op)`. -/
  | startOp
  /-- `complete()`: destroy and deallocate the state. -/
  | complete
  deriving Repr, DecidableEq, Inhabited

/-- [exec.spawn]/3: the exposition-only class `spawn-state-base`, whose
virtual `complete()` destroys the state once the sender has completed. -/
class SpawnStateBase (α : Type) where
  /-- `complete()`. -/
  complete : α → List SpawnAction

/-- [exec.spawn]/4: `spawn-receiver` has `set_value()` and `set_stopped()`,
each calling `state->complete()`. There is no `set_error`, so a sender that
can complete with `set_error_t` cannot be connected to it. -/
structure SpawnReceiver where
  /-- `state`. -/
  state : Nat

/-- The completion signatures a `spawn-receiver` accepts. -/
def spawnReceiverSigs : CompletionSignatures := ⟨[⟨.setValue, []⟩, ⟨.setStopped, []⟩]⟩

/-- A sender can be spawned only if it has no `set_error_t` completion
signature and completes with no values (`set_value_t()`) or `set_stopped_t()`. -/
def spawnSenderSigsOk (sigs : CompletionSignatures) : Bool :=
  sigs.sigs.all (fun s => s == ⟨.setValue, []⟩ || s == ⟨.setStopped, []⟩)

/-- [exec.spawn]/4: `set_value()` calls `state->complete()`. -/
def SpawnReceiver.setValue (_r : SpawnReceiver) [SpawnStateBase α] (s : α) : List SpawnAction :=
  SpawnStateBase.complete s

/-- [exec.spawn]/4: `set_stopped()` calls `state->complete()`. -/
def SpawnReceiver.setStopped (_r : SpawnReceiver) [SpawnStateBase α] (s : α) : List SpawnAction :=
  SpawnStateBase.complete s

/-- [exec.spawn]/5: `spawn-state<Alloc, Token, Sender>`: the operation state
`op` is `connect_result_t<Sender, spawn-receiver>`, `assoc` is
`token.try_associate()`. -/
structure SpawnState where
  /-- `assoc`: whether `token.try_associate()` yielded an association. -/
  assoc : Bool
  deriving Repr, DecidableEq, Inhabited

instance : SpawnStateBase SpawnState where
  complete := fun _ => [SpawnAction.complete]

/-- [exec.spawn]/6: the constructor initialises `alloc` with `std::move(alloc)`,
`op` with `connect(std::move(sndr), spawn-receiver(this))` and `assoc` with
`token.try_associate()`. -/
def SpawnState.make (tryAssociate : Bool) : SpawnState := ⟨tryAssociate⟩

/-- [exec.spawn]/7: `run()`: `if (assoc) start(op); else complete();`. -/
def SpawnState.run (s : SpawnState) : List SpawnAction :=
  if s.assoc then [.startOp] else [.complete]

/-- If the association fails the state completes immediately without starting
the sender. -/
theorem SpawnState.run_noAssoc {s : SpawnState} (h : s.assoc = false) : s.run = [.complete] := by
  simp [SpawnState.run, h]

/-- If the association succeeds the sender's operation is started. -/
theorem SpawnState.run_assoc {s : SpawnState} (h : s.assoc = true) : s.run = [.startOp] := by
  simp [SpawnState.run, h]

/-- [exec.spawn]/8: `complete()` moves out `assoc` and then destroys and
deallocates `*this`; the state is gone afterwards. -/
def SpawnState.completeEffect (s : SpawnState) : List SpawnAction :=
  SpawnStateBase.complete s

/-- [exec.spawn]/9: `new_sender` is `token.wrap(sndr)`; `alloc` and `senv`
follow the same three cases as for `spawn_future` (`allocChoice`). The
sender connected to the state is `write_env(token.wrap(sndr), senv)`. -/
def spawnNewSender (writeEnv : Ty → Ty → Ty) (wrap : Ty → Ty) (senv : Ty) (sndr : Ty) : Ty :=
  writeEnv (wrap sndr) senv

/-- [exec.spawn]/10: `spawn(sndr, token, env)` has type `void` and allocates
and constructs a `spawn-state` from `alloc`, `write_env(token.wrap(sndr), senv)`
and `token`, then invokes `o.run()`. -/
def spawnEffects (tryAssociate : Bool) : List SpawnAction :=
  (SpawnState.make tryAssociate).run

/-- When the scope accepts the association, `spawn` starts the sender. -/
theorem spawnEffects_assoc : spawnEffects true = [.startOp] := by
  simp [spawnEffects, SpawnState.make, SpawnState.run]

/-- When the scope rejects the association, `spawn` completes at once. -/
theorem spawnEffects_noAssoc : spawnEffects false = [SpawnAction.complete] := by
  simp [spawnEffects, SpawnState.make, SpawnState.run]

/-- `spawn(sndr, token)`: the two-argument form. -/
def spawnWellFormed2 (T : Traits) (Sndr Token : Ty) : Conformance :=
  spawnWellFormed T Sndr Token (.atom "env<>")

/-- [exec.spawn]/11: `spawn(sndr, token)` is expression-equivalent to
`spawn(sndr, token, execution::env<>())`. -/
theorem spawn_default_env (T : Traits) (Sndr Token : Ty) :
    spawnWellFormed2 T Sndr Token = spawnWellFormed T Sndr Token (.atom "env<>") := rfl

end CppStd.Exec.Part03
