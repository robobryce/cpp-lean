import CppStd.Exec.Part04.Basic

/-!
# [exec.coro.util] Coroutine utilities — [exec.as.awaitable] `execution::as_awaitable`
-/

namespace CppStd.Exec.Part04

/-! ### Exposition-only vocabulary -/

/-- `std::exception_ptr` ([propagate.exception] `current_exception`,
[rethrow.exception] `rethrow_exception`). -/
structure ExceptionPtr where
  /-- Identity of the captured exception object. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Effects of the awaitable machinery in order of evaluation. -/
inductive AwaitEvent where
  /-- `start(state)`. -/
  | start
  /-- `MAKE-NOEXCEPT(h.resume())`. -/
  | resume (h : AnyCoroutineHandle)
  /-- `rethrow_exception(eptr)`. -/
  | rethrow (e : ExceptionPtr)
  deriving Repr, DecidableEq

/-- `sender-awaitable<Sndr, Promise>::result`, a
`variant<monostate, result-type, exception_ptr>` whose `result-type` is
`unit` when the `value-type` is `void` (`none`) and the `value-type`
otherwise ([exec.as.awaitable]/2). -/
inductive AwaitResult (V : Type) where
  /-- `variant` index `0`: nothing was set. -/
  | monostate
  /-- Index `1`: the value completion datums (`none` = `unit`). -/
  | result (v : Option V)
  /-- Index `2`: the captured exception. -/
  | exception (e : ExceptionPtr)
  deriving Repr, DecidableEq

/-- Index of the variant alternative. -/
def AwaitResult.index : AwaitResult V → Nat
  | .monostate => 0
  | .result _ => 1
  | .exception _ => 2

/-- The `awaitable-receiver` object ([exec.as.awaitable]/3): it refers to the
`result` variant and to the continuation. -/
structure AwaitableReceiver (V P : Type) where
  /-- The `result` variant the receiver writes to (`result-ptr`). -/
  result : AwaitResult V
  /-- `continuation`: the handle of the coroutine that awaits. -/
  continuation : CoroutineHandle P
  deriving Repr

/-- `await_ready()`, `await_suspend(h)` and `await_resume()` of an awaiter
([expr.await]); exposition concept `is-awaitable<A, Promise>`. -/
structure Awaiter (A P V : Type) where
  /-- `await_ready()`. -/
  awaitReady : A → Bool
  /-- `await_suspend(h)`, as the effects it performs. -/
  awaitSuspend : A → CoroutineHandle P → List AwaitEvent
  /-- `await_resume()`: `none` = no result is defined for this state. -/
  awaitResume : A → Option (Except ExceptionPtr (Option V))

/-! ### The `awaitable-sender` concept ([exec.as.awaitable]/1) -/

/-- Exposition-only concept `awaitable-sender<Sndr, Promise>`: the sender is
a `single-sender` for the promise's environment, is a `sender-to` the
`awaitable-receiver`, and the promise has an `unhandled_stopped()` returning
something convertible to `coroutine_handle<>`. The three components are
predicates owned by [exec.snd.general] and [expr.await]; the concept is their
conjunction. -/
structure AwaitableSender (Sndr Promise : Type) where
  /-- `single-sender<Sndr, env_of_t<Promise>>`. -/
  singleSender : Prop
  /-- `sender-to<Sndr, sender-awaitable<Sndr, Promise>::awaitable-receiver>`. -/
  senderTo : Prop
  /-- `requires (Promise& p) { { p.unhandled_stopped() } -> convertible_to<coroutine_handle<>>; }`. -/
  unhandledStopped : Prop

/-- Exposition-only concept `has-queryable-await-completion-adaptor<Sndr>`:
`sender<Sndr>` and `get_await_completion_adaptor(get_env(sender))` is a valid
expression. -/
structure HasQueryableAwaitCompletionAdaptor (Sndr : Type) where
  /-- `sender<Sndr>`. -/
  sender : Prop
  /-- `get_await_completion_adaptor(get_env(sndr))` is well-formed. -/
  queryWellFormed : Prop

/-! ### `sender-awaitable<Sndr, Promise>` ([exec.as.awaitable]/2) -/

/-- The state of a `sender-awaitable` object: the `result` variant and the
operation state produced by `connect`. -/
structure SenderAwaitable (V P Op : Type) where
  /-- `result`. -/
  result : AwaitResult V
  /-- `state`, of type `connect_result_t<Sndr, awaitable-receiver>`. -/
  op : Op
  deriving Repr

/-- Evaluation of `MAKE-NOEXCEPT(h.resume())` ([exec.as.awaitable]/4). -/
def makeNoexceptResume (h : CoroutineHandle P) : List AwaitEvent := [.resume h.toAny]

/-- `set_value(rcvr, vs...)` ([exec.as.awaitable]/4): `emplace<1>(vs...)`, or
`emplace<2>(current_exception())` if that throws (`threw = some e`), then
resumes the continuation. -/
def awaitableSetValue (st : AwaitableReceiver V P) (vs : Option V)
    (threw : Option ExceptionPtr) : AwaitableReceiver V P × List AwaitEvent :=
  ( { st with
      result := match threw with
        | some e => .exception e
        | none => .result vs },
    makeNoexceptResume st.continuation )

/-- `set_error(rcvr, err)` ([exec.as.awaitable]/4): `emplace<2>(AS-EXCEPT-PTR(err))`,
or `emplace<2>(current_exception())` if that throws, then resumes. -/
def awaitableSetError (st : AwaitableReceiver V P) (err : ExceptionPtr)
    (threw : Option ExceptionPtr) : AwaitableReceiver V P × List AwaitEvent :=
  ( { st with
      result := .exception (match threw with
        | some e => e
        | none => err) },
    makeNoexceptResume st.continuation )

/-- `set_stopped(rcvr)` ([exec.as.awaitable]/4): resumes
`static_cast<coroutine_handle<>>(continuation.promise().unhandled_stopped())`;
nothing is written to `result`. -/
def awaitableSetStopped (unhandledStopped : P → AnyCoroutineHandle)
    (st : AwaitableReceiver V P) : AwaitableReceiver V P × List AwaitEvent :=
  (st, [.resume (unhandledStopped st.continuation.promise)])

theorem awaitableSetStopped_result_unchanged (unhandledStopped : P → AnyCoroutineHandle)
    (st : AwaitableReceiver V P) :
    (awaitableSetStopped unhandledStopped st).1.result = st.result := rfl

/-- Every completion operation on an awaitable receiver ends by resuming
exactly one coroutine handle. -/
theorem awaitableSetValue_events (st : AwaitableReceiver V P) (vs : Option V)
    (threw : Option ExceptionPtr) :
    ∃ h, (awaitableSetValue st vs threw).2 = [.resume h] := ⟨_, rfl⟩

theorem awaitableSetError_events (st : AwaitableReceiver V P) (err : ExceptionPtr)
    (threw : Option ExceptionPtr) :
    ∃ h, (awaitableSetError st err threw).2 = [.resume h] := ⟨_, rfl⟩

theorem awaitableSetValue_index (st : AwaitableReceiver V P) (vs : Option V)
    (threw : Option ExceptionPtr) :
    ((awaitableSetValue st vs threw).1).result.index = if threw.isSome then 2 else 1 := by
  cases threw <;> simp [awaitableSetValue, AwaitResult.index]

/-- If `set_value` does not throw, the result holds the datums (`get<1>`). -/
theorem awaitableSetValue_no_throw (st : AwaitableReceiver V P) (vs : Option V) :
    (awaitableSetValue st vs none).1.result = .result vs := by
  simp [awaitableSetValue]

/-- `get_env(crcvr).query(tag, as...)` is expression-equivalent to
`tag(get_env(as_const(crcvr.continuation.promise())), as...)`
([exec.as.awaitable]/4, last bullet): the receiver's environment *is* the
environment of the continuation's promise, for every forwarding query. -/
def awaitableReceiverEnv (promiseEnv : P → Env R) (crcvr : AwaitableReceiver V P) :
    Env R :=
  promiseEnv crcvr.continuation.promise

theorem awaitableReceiverEnv_query (promiseEnv : P → Env R) [BEq R]
    (crcvr : AwaitableReceiver V P) (tag : Query) :
    (awaitableReceiverEnv promiseEnv crcvr).query tag =
      (promiseEnv crcvr.continuation.promise).query tag := rfl

/-- `sender-awaitable(Sndr&& sndr, Promise& p)` ([exec.as.awaitable]/5): the
receiver refers to `result` and to `coroutine_handle<Promise>::from_promise(p)`,
and `state` is `connect(std::forward<Sndr>(sndr), awaitable-receiver)`. -/
def SenderAwaitable.construct (connect : Sndr → AwaitableReceiver V P → Op)
    (fromPromise : P → CoroutineHandle P) (sndr : Sndr) (p : P) :
    SenderAwaitable V P Op :=
  let rcvr : AwaitableReceiver V P := ⟨.monostate, fromPromise p⟩
  ⟨.monostate, connect sndr rcvr⟩

/-- `await_ready()` is `false` and `await_suspend(h)` starts the operation
state ([exec.as.awaitable]/2). -/
def senderAwaitableResume : AwaitResult V → Option (Except ExceptionPtr (Option V))
  | .monostate => none
  | .exception e => some (.error e)
  | .result v => some (.ok v)

def senderAwaitableAwaiter : Awaiter (SenderAwaitable V P Op) P V :=
  { awaitReady := fun _ => false
    awaitSuspend := fun _ _ => [.start]
    awaitResume := fun a => senderAwaitableResume a.result }

/-- `await_ready()` is always `false`. -/
theorem senderAwaitable_awaitReady (a : SenderAwaitable V P Op) :
    senderAwaitableAwaiter.awaitReady a = false := rfl

/-- `await_suspend(h)` performs `start(state)`. -/
theorem senderAwaitable_awaitSuspend (a : SenderAwaitable V P Op) (h : CoroutineHandle P) :
    senderAwaitableAwaiter.awaitSuspend a h = [.start] := rfl

/-- `await_resume()` ([exec.as.awaitable]/6): rethrows `get<2>(result)` if the
index is `2`, otherwise returns `std::forward<value-type>(get<1>(result))`. -/
theorem senderAwaitable_awaitResume_exception (a : SenderAwaitable V P Op) (e : ExceptionPtr)
    (h : a.result = .exception e) :
    senderAwaitableAwaiter.awaitResume a = some (.error e) := by simp [senderAwaitableAwaiter, senderAwaitableResume, h]

theorem senderAwaitable_awaitResume_result (a : SenderAwaitable V P Op) (vs : Option V)
    (h : a.result = .result vs) :
    senderAwaitableAwaiter.awaitResume a = some (.ok vs) := by simp [senderAwaitableAwaiter, senderAwaitableResume, h]

/-- After an error completion, `await_resume` rethrows: index `2` iff error. -/
theorem senderAwaitable_rethrow_iff (a : SenderAwaitable V P Op) :
    (∃ e, senderAwaitableAwaiter.awaitResume a = some (.error e)) ↔
      a.result.index = 2 := by
  simp only [senderAwaitableAwaiter]
  cases a.result with
  | monostate => simp [senderAwaitableResume, AwaitResult.index]
  | exception e => simp [senderAwaitableResume, AwaitResult.index]
  | result v => simp [senderAwaitableResume, AwaitResult.index]

/-! ### `as_awaitable(expr, p)` ([exec.as.awaitable]/7) -/

/-- The ordered alternatives of `as_awaitable(expr, p)`. -/
inductive AsAwaitableAlt where
  /-- `expr.as_awaitable(p)`, if well-formed. Mandates `is-awaitable<A, Promise>`
  where `A` is the type of that expression. -/
  | member
  /-- `adapt-for-await-completion(transform_sender(expr, get_env(p))).as_awaitable(p)`
  if well-formed, `sender_in<Expr, env_of_t<Promise>>` and
  `single-sender-value-type<Expr, env_of_t<Promise>>` well-formed. -/
  | adapted
  /-- `(void(p), expr)` if `decltype(GET-AWAITER(expr))` satisfies
  `is-awaiter<Promise>`. -/
  | awaiter
  /-- `sender-awaitable(adapt-for-await-completion(transform_sender(expr, get_env(p))), p)`
  if `sender_in<Expr, env_of_t<Promise>>` and the value type is well-formed. -/
  | senderAwaitable
  /-- `(void(p), expr)`. -/
  | plain
  deriving Repr, DecidableEq, Inhabited

/-- The well-formedness facts an expression `expr` of type `Expr` presents to
the dispatch. -/
structure AsAwaitableFacts where
  /-- `expr.as_awaitable(p)` is well-formed and satisfies the mandate. -/
  memberOk : Bool
  /-- The adapted `.as_awaitable(p)` expression is well-formed with its two
  additional conditions. -/
  adaptedOk : Bool
  /-- `decltype(GET-AWAITER(expr))` satisfies `is-awaiter<Promise>`. -/
  awaiterOk : Bool
  /-- `sender_in<Expr, env_of_t<Promise>>` and the single-sender value type
  is well-formed. -/
  senderAwaitableOk : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The condition under which an alternative is selected. -/
def AsAwaitableAlt.conditional : AsAwaitableAlt → AsAwaitableFacts → Bool
  | .member, f => f.memberOk
  | .adapted, f => f.adaptedOk
  | .awaiter, f => f.awaiterOk
  | .senderAwaitable, f => f.senderAwaitableOk
  | .plain, _ => true

/-- The alternative chosen by `as_awaitable`: the first whose condition
holds; `plain` always holds, so the choice is total. -/
def selectAsAwaitable (f : AsAwaitableFacts) : AsAwaitableAlt :=
  if f.memberOk then .member
  else if f.adaptedOk then .adapted
  else if f.awaiterOk then .awaiter
  else if f.senderAwaitableOk then .senderAwaitable
  else .plain

/-- The selected alternative satisfies its condition. -/
theorem selectAsAwaitable_cond (f : AsAwaitableFacts) :
    (selectAsAwaitable f).conditional f = true := by
  unfold selectAsAwaitable AsAwaitableAlt.conditional
  cases f with
  | mk m a w s => cases m <;> cases a <;> cases w <;> cases s <;> decide

/-- If `expr.as_awaitable(p)` is well-formed it is selected. -/
theorem selectAsAwaitable_member (f : AsAwaitableFacts) (h : f.memberOk = true) :
    selectAsAwaitable f = .member := by
  simp [selectAsAwaitable, h]

/-- Otherwise the adapted alternative if its conditions hold. -/
theorem selectAsAwaitable_adapted (f : AsAwaitableFacts) (h : f.adaptedOk = true)
    (hm : f.memberOk = false) : selectAsAwaitable f = .adapted := by
  simp [selectAsAwaitable, h, hm]

/-- Otherwise the plain awaiter if `GET-AWAITER(expr)` is an awaiter. -/
theorem selectAsAwaitable_awaiter (f : AsAwaitableFacts) (h : f.awaiterOk = true)
    (hm : f.memberOk = false) (ha : f.adaptedOk = false) :
    selectAsAwaitable f = .awaiter := by
  simp [selectAsAwaitable, h, hm, ha]

/-- Otherwise `sender-awaitable` if the sender conditions hold. -/
theorem selectAsAwaitable_senderAwaitable (f : AsAwaitableFacts) (h : f.senderAwaitableOk = true)
    (hm : f.memberOk = false) (ha : f.adaptedOk = false) (hw : f.awaiterOk = false) :
    selectAsAwaitable f = .senderAwaitable := by
  simp [selectAsAwaitable, h, hm, ha, hw]

/-- Otherwise `plain`. -/
theorem selectAsAwaitable_plain (f : AsAwaitableFacts) (hm : f.memberOk = false)
    (ha : f.adaptedOk = false) (hw : f.awaiterOk = false) (hs : f.senderAwaitableOk = false) :
    selectAsAwaitable f = .plain := by
  simp [selectAsAwaitable, hm, ha, hw, hs]

/-- `as_awaitable(expr, p)` is ill-formed if `p` is not an lvalue. -/
def asAwaitableWellFormed (pIsLvalue : Bool) (_f : AsAwaitableFacts) : Conformance :=
  if pIsLvalue then .wellFormed else .illFormed

/-- `adapt-for-await-completion(s)` ([exec.as.awaitable]/8). -/
inductive AdaptForAwaitCompletionAlt where
  /-- `get_await_completion_adaptor(get_env(s))(s)`, with `s` evaluated once. -/
  | adaptor
  /-- `s`. -/
  | identity
  deriving Repr, DecidableEq, Inhabited

/-- The choice: the adaptor if `get_await_completion_adaptor(get_env(s))(s)` is
well-formed, otherwise `s`. -/
def adaptForAwaitCompletion (adaptorWellFormed : Bool) : AdaptForAwaitCompletionAlt :=
  if adaptorWellFormed then .adaptor else .identity

theorem adaptForAwaitCompletion_spec (adaptorWellFormed : Bool) :
    adaptForAwaitCompletion adaptorWellFormed = .adaptor ↔ adaptorWellFormed = true := by
  simp [adaptForAwaitCompletion]

/-- The adapted expression's well-formedness as required by alternatives
`adapted` and `senderAwaitable`: the sender-in and value-type conditions
together with well-formedness of the adaptor. -/
def adaptedSenderOk (senderIn : Bool) (valueTypeWellFormed : Bool) (adaptorWellFormed : Bool) :
    Bool := senderIn && valueTypeWellFormed && adaptorWellFormed

/-- Both sender-based alternatives need `sender_in` and the value type; if
either fails, neither is selected unless the conditions say otherwise. -/
theorem adaptedSenderOk_false (senderIn valueTypeWellFormed : Bool)
    (h : senderIn = false ∨ valueTypeWellFormed = false) (a : Bool) :
    adaptedSenderOk senderIn valueTypeWellFormed a = false := by
  cases h <;> simp [adaptedSenderOk, *]

end CppStd.Exec.Part04
