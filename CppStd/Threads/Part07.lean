import CppStd.Threads.Part07.Prelude
import CppStd.Threads.Part07.Syn
import CppStd.Threads.Part07.State
import CppStd.Threads.Part07.Sync
import CppStd.Threads.Part07.Errors
import CppStd.Threads.Part07.Classes
import CppStd.Threads.Part07.Promise
import CppStd.Threads.Part07.PromiseSet
import CppStd.Threads.Part07.UniqueFuture
import CppStd.Threads.Part07.FutureOps
import CppStd.Threads.Part07.SharedFuture
import CppStd.Threads.Part07.Async
import CppStd.Threads.Part07.Task

/-!
# threads-07: [futures]

This unit covers the `[futures]` clause of the working draft
(`threads.tex` lines 11396–13188): the overview, the synopsis, the error
handling (`future_errc`, `future_error`), the shared state, `promise`,
`future`, `shared_future`, `async` and `packaged_task`.

The modules under `CppStd/Threads/Part07/` develop the model in order:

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
