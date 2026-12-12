import CppStd.U.Threads07.Prelude
import CppStd.U.Threads07.Syn
import CppStd.U.Threads07.State
import CppStd.U.Threads07.Sync
import CppStd.U.Threads07.Errors
import CppStd.U.Threads07.Classes
import CppStd.U.Threads07.Promise
import CppStd.U.Threads07.PromiseSet
import CppStd.U.Threads07.UniqueFuture
import CppStd.U.Threads07.FutureOps
import CppStd.U.Threads07.SharedFuture
import CppStd.U.Threads07.Async
import CppStd.U.Threads07.Task

/-!
# threads-07: [futures]

This unit covers the `[futures]` clause of the working draft
(`threads.tex` lines 11396–13188): the overview, the synopsis, the error
handling (`future_errc`, `future_error`), the shared state, `promise`,
`future`, `shared_future`, `async` and `packaged_task`.

The modules under `CppStd/U/Threads07/` develop the model in order:

* `Prelude` — exceptions, error codes/categories, outcomes, and the
  `MemberSpec` structure used to specify every member (preconditions, effects,
  return value, exceptions).
* `Syn` — `launch`, `future_errc`, `future_status` and the synopsis of the
  clause.
* `State` — the shared state ([futures.state]) and the system of states
  `FutureSys`.
* `Sync` — accesses, traces, happens-before and data races.
* `Errors` — the `future` error category and `future_error`.
* `Classes` — the abstract states of `promise`, `future`, `shared_future`
  and `packaged_task`.
* `Promise`, `PromiseSet` — the `promise` class template.
* `UniqueFuture`, `FutureOps` — the `future` class template and its members.
* `SharedFuture` — the `shared_future` class template.
* `Async` — the `async` function template.
* `Task` — the `packaged_task` class template.
-/
