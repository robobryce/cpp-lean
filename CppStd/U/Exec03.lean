import CppStd.U.Exec03.Types
import CppStd.U.Exec03.Signatures
import CppStd.U.Exec03.Traits
import CppStd.U.Exec03.IntoVariant
import CppStd.U.Exec03.StoppedOptional
import CppStd.U.Exec03.Associate
import CppStd.U.Exec03.StopWhen
import CppStd.U.Exec03.SpawnFuture
import CppStd.U.Exec03.Spawn
import CppStd.U.Exec03.Consumers
import CppStd.U.Exec03.Envs
import CppStd.U.Exec03.RunLoop

/-!
# Execution library, unit exec-03 ([exec.into.variant] – [exec.run.loop.members])

This unit formalizes the following subclauses of the C++ working draft
(`exec.tex`, lines 5035–7037) in Lean 4 without external dependencies.
Each subclause lives in a helper module under `CppStd/U/Exec03/`, all in
the namespace `CppStd.Exec03`.

| Subclause | Module | Content |
|---|---|---|
| [exec.into.variant] | `Exec03.IntoVariant` | `into_variant`, its `impls-for` |
| [exec.stopped.opt], [exec.stopped.err] | `Exec03.StoppedOptional` | `stopped_as_optional`, `stopped_as_error` |
| [exec.associate] | `Exec03.Associate` | `associate`, `associate-data` |
| [exec.stop.when] | `Exec03.StopWhen` | exposition-only `stop-when` |
| [exec.spawn.future] | `Exec03.SpawnFuture` | `spawn_future`, `spawn-future-state` |
| [exec.consumers], [exec.sync.wait], [exec.sync.wait.var] | `Exec03.Consumers` | `sync_wait`, `sync_wait_with_variant` |
| [exec.spawn] | `Exec03.Spawn` | `spawn`, `spawn-state` |
| [exec.cmplsig] | `Exec03.Signatures` | `completion_signatures`, `value_types_of_t`, ... |
| [exec.envs], [exec.prop], [exec.env] | `Exec03.Envs` | `prop`, `env` |
| [exec.ctx], [exec.run.loop.*] | `Exec03.RunLoop` | `run_loop` |

Shared vocabulary: the type model `Ty` and its values (`Exec03.Types`),
completion signatures (`Exec03.Signatures`), and the trait interface
parameterizing concepts defined in other units (`Exec03.Traits`).

Well-formedness results are classified with `CppStd.Core.Conformance`;
behavioral requirements with `CppStd.Core.BehaviorClass`.
-/

namespace CppStd.Exec03

/-! ## Cross-subclause statements -/

/-- The adaptors of this unit are all `basic-sender`s whose tag is one of
the five tags handled here; `sender-for<S, Tag>` decides for each. -/
theorem senderFor_tags (T : Traits) (S : Ty) (tag : AdaptorTag) :
    senderFor T S tag = (T.sender S && tagOf? S == some tag) := rfl

/-- `sync_wait` of a sender that only completes with `set_value_t()` runs on
a fresh `run_loop` and, by [exec.run.loop.members]/3–4, finishes the loop
with an empty queue. -/
example : (RunLoop.new.finish.run 1).state = .finished := RunLoop.run_finish_empty _ rfl

/-- The result type of `sync_wait` for a `set_value_t()` sender is an engaged
`optional<tuple<>>`, as mandated by [exec.sync.wait]/1: exactly one value
completion signature. -/
example : (syncWaitResultType justSigs).isSome = true := rfl

end CppStd.Exec03
