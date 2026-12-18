import CppStd.Exec.Part04.Basic

/-!
# [exec.with.awaitable.senders] `execution::with_awaitable_senders`
-/

namespace CppStd.Exec.Part04

/-! ### State -/

/-- What `unhandled_stopped()` arranges: resume a coroutine handle or
terminate the program (`default-unhandled-stopped` is `[[noreturn]]`). -/
inductive StoppedOutcome where
  /-- `h.resume()` on the returned `coroutine_handle<>`. -/
  | resume (h : AnyCoroutineHandle)
  /-- `terminate()`. -/
  | terminate
  deriving Repr, DecidableEq, Inhabited

/-- `with_awaitable_senders<Promise>` ([exec.with.awaitable.senders]/2): the
base class of a promise type holds the continuation and a stopped handler. -/
structure WithAwaitableSenders where
  /-- `continuation`: the handle of the coroutine to resume when a sender
  completes; default-constructed (address `0`). -/
  continuation : AnyCoroutineHandle
  /-- `stopped-handler`: what `unhandled_stopped()` does with `continuation.address()`. -/
  stoppedHandler : Nat → StoppedOutcome

instance : Inhabited WithAwaitableSenders :=
  ⟨⟨⟨0⟩, fun _ => .terminate⟩⟩

/-- `default-unhandled-stopped(void*) noexcept`: calls `terminate()`. -/
def defaultUnhandledStopped : Nat → StoppedOutcome := fun _ => .terminate

/-- A freshly constructed `with_awaitable_senders` has no continuation and
the default stopped handler. -/
def WithAwaitableSenders.fresh : WithAwaitableSenders :=
  ⟨⟨0⟩, defaultUnhandledStopped⟩

/-! ### `set_continuation(h)` ([exec.with.awaitable.senders]/3) -/

/-- Effects of `set_continuation(h)` ([exec.with.awaitable.senders]/3):
`continuation = h`; then, if `OtherPromise` has `unhandled_stopped()`
(`hasUnhandledStopped = true`), the stopped handler becomes one that returns
`coroutine_handle<OtherPromise>::from_address(p).promise().unhandled_stopped()`,
otherwise it is `default-unhandled-stopped`. -/
def WithAwaitableSenders.setContinuation
    (hasUnhandledStopped : Bool) (otherUnhandledStopped : Nat → AnyCoroutineHandle)
    (w : WithAwaitableSenders) (h : CoroutineHandle P) : WithAwaitableSenders :=
  if hasUnhandledStopped then
    { w with
      continuation := h.toAny
      stoppedHandler := fun p => .resume (otherUnhandledStopped p) }
  else
    { w with
      continuation := h.toAny
      stoppedHandler := defaultUnhandledStopped }

/-- `continuation()` ([exec.with.awaitable.senders]/2). -/
def WithAwaitableSenders.getContinuation (w : WithAwaitableSenders) : AnyCoroutineHandle :=
  w.continuation

/-- `unhandled_stopped()` ([exec.with.awaitable.senders]/2):
`stopped-handler(continuation.address())`. -/
def WithAwaitableSenders.unhandledStopped (w : WithAwaitableSenders) : StoppedOutcome :=
  w.stoppedHandler w.continuation.address

theorem setContinuation_continuation (hasUnhandledStopped : Bool)
    (otherUnhandledStopped : Nat → AnyCoroutineHandle) (w : WithAwaitableSenders)
    (h : CoroutineHandle P) :
    (w.setContinuation hasUnhandledStopped otherUnhandledStopped h).continuation = h.toAny := by
  simp only [WithAwaitableSenders.setContinuation]
  split <;> rfl

/-- After `set_continuation(h)` where `OtherPromise` has no `unhandled_stopped`,
a stopped completion terminates the program. -/
theorem unhandledStopped_terminate_without_other (w : WithAwaitableSenders)
    (h : CoroutineHandle P)
    (otherUnhandledStopped : Nat → AnyCoroutineHandle) :
    (w.setContinuation false otherUnhandledStopped h).unhandledStopped = .terminate := by
  simp [WithAwaitableSenders.setContinuation, WithAwaitableSenders.unhandledStopped,
    defaultUnhandledStopped]

/-- After `set_continuation(h)` where `OtherPromise` has `unhandled_stopped`,
a stopped completion resumes the handle returned by the other promise's
`unhandled_stopped()`. -/
theorem unhandledStopped_resume_with_other (w : WithAwaitableSenders)
    (h : CoroutineHandle P) (otherUnhandledStopped : Nat → AnyCoroutineHandle) :
    (w.setContinuation true otherUnhandledStopped h).unhandledStopped =
      .resume (otherUnhandledStopped h.toAny.address) := by
  simp [WithAwaitableSenders.setContinuation, WithAwaitableSenders.unhandledStopped,
    CoroutineHandle.toAny]

/-! ### `await_transform(value)` ([exec.with.awaitable.senders]/4) -/

/-- `await_transform(Value&& value)` ([exec.with.awaitable.senders]/1, /2) returns
`as_awaitable(std::forward<Value>(value), static_cast<Promise&>(*this))`. -/
def WithAwaitableSenders.awaitTransform (asAwaitable : Value → WithAwaitableSenders → Result)
    (w : WithAwaitableSenders) (value : Value) : Result :=
  asAwaitable value w

/-- `await_transform` is exactly `as_awaitable` applied to the promise. -/
theorem awaitTransform_eq (asAwaitable : Value → WithAwaitableSenders → Result)
    (w : WithAwaitableSenders) (value : Value) :
    w.awaitTransform asAwaitable value = asAwaitable value w := rfl

end CppStd.Exec.Part04
