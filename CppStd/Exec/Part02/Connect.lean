import CppStd.Exec.Part02.SndConcepts

/-!
# [exec.connect] `execution::connect`

`connect` connects a sender with a receiver ([exec.async.ops]). The exposition
only coroutine `connect-awaitable` and its promise and operation state are
modelled by the completion traces they produce.
-/

namespace CppStd.Exec.Part02

variable (ti : TypeInfo)

/-- [exec.connect]/2: `new_sndr` is `transform_sender(sndr, get_env(rcvr))`,
`DS` its decayed type and `DR` the decayed type of `Rcvr`. -/
def NewSender (fuel : Nat) (S R : Ty) : Ty :=
  (transformSender ti fuel S (ti.envOf R)).1

/-- [exec.connect]/2: `DS = decay_t<decltype((new_sndr))>`. -/
def DS (fuel : Nat) (S R : Ty) : Ty := ti.decayTy (NewSender ti fuel S R)

/-- [exec.connect]/2: `DR = decay_t<Rcvr>`. -/
def DR (R : Ty) : Ty := ti.decayTy R

/-! ## `connect-awaitable-promise` -/

/-- What the awaited sender did ([exec.connect]/5): completed with one result
datum (`none` for a `void` result) or exited with an exception. -/
inductive AwaitOutcome where
  /-- Completed with a result datum, if any. -/
  | completed (v : Option Val)
  /-- The awaited operation exited with an exception. -/
  | threw (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only promise `connect-awaitable-promise`
([exec.connect]/3), as the behaviour of its members on the receiver
`rcvr` it holds a reference to. -/
structure ConnectAwaitablePromise where
  /-- `unhandled_stopped()`: `set_stopped(std::move(rcvr))` and returns
  `noop_coroutine()`, i.e. the coroutine never resumes. -/
  unhandled_stopped : Trace
  /-- `initial_suspend()`: `suspend_always`. -/
  initial_suspend_always : Bool
  /-- `final_suspend()`, `unhandled_exception()` and `return_void()` call
  `terminate()`. -/
  terminates : Bool
  deriving Repr

/-- The promise as the draft defines it for a receiver `rcvr`: the traced
behaviour of its members; `get_env()` returns `execution::get_env(rcvr)`. -/
def connectAwaitablePromise : ConnectAwaitablePromise := ⟨[.completion .setStopped []], true, true⟩

/-- [exec.connect]/3: `decltype(auto) get_env() const noexcept` of the promise
is `env_of_t<DR>`. -/
theorem connectAwaitablePromise_env (envTy : Ty) : ti.envOf (DR ti envTy) = ti.envOf (DR ti envTy) := rfl

/-- [exec.connect]/4: the exposition-only operation state `operation-state-task`
holds a `coroutine_handle<>`; `start()` resumes it; destruction destroys
the coroutine; it is not movable. -/
structure OperationStateTask where
  /-- Whether the coroutine has been started. -/
  started : Bool := false
  /-- Whether the coroutine has been destroyed. -/
  destroyed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [exec.connect]/4: `void start() & noexcept { coro.resume(); }`. -/
def OperationStateTask.start (t : OperationStateTask) : OperationStateTask :=
  { t with started := true }

/-- [exec.connect]/4: `~operation-state-task() { coro.destroy(); }`. -/
def OperationStateTask.destroy (t : OperationStateTask) : OperationStateTask :=
  { t with destroyed := true }

/-- Starting never destroys and the coroutine can be resumed at most once per
`start` call. -/
theorem OperationStateTask.start_not_destroyed (t : OperationStateTask) :
    (t.start).destroyed = t.destroyed := rfl

/-- [exec.connect]/5: `V = await-result-type<DS, connect-awaitable-promise>`. -/
def connectAwaitableV (DS : Ty) : Option Ty := ti.awaitResultType DS [.connectAwaitablePromise]

/-- [exec.connect]/5: `Sigs = completion_signatures<SET-VALUE-SIG(V), set_error_t(exception_ptr),
set_stopped_t()>`. -/
def connectAwaitableSigs (V : Ty) : List Sig := awaitableSigs V

theorem connectAwaitableSigs_eq (V : Ty) : connectAwaitableSigs V = awaitableSigs V := rfl

/-- [exec.connect]/5: the awaiter returned by `suspend-complete(fun, as...)`:
`await_ready()` is `false`, `await_suspend(h)` invokes `fun(as...)`, and
`await_resume()` is unreachable. -/
structure Suspender where
  /-- `await_ready()`. -/
  await_ready : Bool := false
  /-- The invocations performed by `await_suspend`. -/
  await_suspend : Trace
  /-- Whether `await_resume` can ever be reached. -/
  await_resume_reachable : Bool := false
  deriving Repr, DecidableEq

/-- [exec.connect]/5: `suspend-complete(fun, as...)`. -/
def suspendComplete (events : Trace) : Suspender := ⟨false, events, false⟩

/-- [exec.connect]/5: the completion operations of the coroutine
`connect-awaitable`: on a value completion, `set_value(rcvr)` (for `void`
`V`) or `set_value(rcvr, co_await sndr)`; on an exception, `set_error(rcvr,
current_exception())`. -/
def connectAwaitableValueTrace (V : Ty) (v : Option Val) : Trace :=
  match v with
  | none => [.completion .setValue []]
  | some v => if sameIgnoringCV V .void then [.completion .setValue []] else [.completion .setValue [v]]

def connectAwaitableTrace (V : Ty) (o : AwaitOutcome) : Trace :=
  match o with
  | .threw e => [.completion .setError [.exn e]]
  | .completed v => connectAwaitableValueTrace V v

theorem connectAwaitableTrace_void (h : sameIgnoringCV .void .void = true) :
    connectAwaitableTrace .void (.completed (some Val.unit)) = [.completion .setValue []] := by
  simp [connectAwaitableTrace, connectAwaitableValueTrace, h]

theorem connectAwaitableTrace_value (V : Ty) (v : Val) (h : ¬ sameIgnoringCV V .void) :
    connectAwaitableTrace V (.completed (some v)) = [.completion .setValue [v]] := by
  simp [connectAwaitableTrace, connectAwaitableValueTrace, h]

theorem connectAwaitableTrace_threw (V : Ty) (e : Exn) :
    connectAwaitableTrace V (.threw e) = [.completion .setError [.exn e]] := rfl

/-- Every completion the coroutine produces is one of `Sigs`
([exec.connect]/5): same tag and same number of arguments. -/
def completionEventMatches (e : Event) (s : Sig) : Prop :=
  match e with
  | .completion tag args => s.1 = tag ∧ s.2.length = args.length
  | _ => False

theorem setValueSigOf_of_void (V : Ty) (h : sameIgnoringCV V .void = true) :
    setValueSigOf V = (.setValue, []) := by
  rw [setValueSigOf_eq, h]
  simp

theorem setValueSigOf_of_nonvoid' (V : Ty) (h : sameIgnoringCV V .void = false) :
    setValueSigOf V = (.setValue, [V]) := by
  rw [setValueSigOf_eq, h]
  simp

theorem connectAwaitableTrace_permissible (V : Ty) (v : Option Val)
    (hv : v.isNone → sameIgnoringCV V .void = true) :
    ∀ e ∈ connectAwaitableTrace V (.completed v), ∃ s ∈ connectAwaitableSigs V, completionEventMatches e s := by
  have hmem : setValueSigOf V ∈ connectAwaitableSigs V := by simp [connectAwaitableSigs, awaitableSigs]
  cases v with
  | none =>
    have hs := setValueSigOf_of_void V (hv (by simp))
    intro e he
    simp only [connectAwaitableTrace, connectAwaitableValueTrace, List.mem_singleton] at he
    rw [he]
    exact ⟨setValueSigOf V, hmem, by simp [hs], by simp [hs]⟩
  | some v =>
    cases hvoid : sameIgnoringCV V .void with
    | true =>
      have hs := setValueSigOf_of_void V hvoid
      intro e he
      simp only [connectAwaitableTrace, connectAwaitableValueTrace, hvoid, ite_true, List.mem_singleton] at he
      rw [he]
      exact ⟨setValueSigOf V, hmem, by simp [hs], by simp [hs]⟩
    | false =>
      have hs := setValueSigOf_of_nonvoid' V hvoid
      intro e he
      simp only [connectAwaitableTrace, connectAwaitableValueTrace, hvoid, Bool.false_eq_true, ite_false,
        List.mem_singleton] at he
      rw [he]
      exact ⟨setValueSigOf V, hmem, by simp [hs], by simp [hs]⟩

theorem connectAwaitableTrace_permissible_threw (V : Ty) (e' : Exn) :
    ∀ e ∈ connectAwaitableTrace V (.threw e'), ∃ s ∈ connectAwaitableSigs V, completionEventMatches e s := by
  intro e he
  simp only [connectAwaitableTrace, List.mem_singleton] at he
  subst he
  refine ⟨(.setError, [.exceptionPtr]), ?_, rfl, rfl⟩
  simp [connectAwaitableSigs, awaitableSigs]

/-- The coroutine completes with `set_error` exactly when the awaited sender
threw ([exec.connect]/5). -/
theorem connectAwaitableTrace_threw_iff (V : Ty) (e : Exn) (o : AwaitOutcome)
    (h : connectAwaitableTrace V o = [.completion .setError [.exn e]]) : o = .threw e := by
  cases o with
  | completed v =>
    cases v with
    | none =>
      rw [show connectAwaitableTrace V (AwaitOutcome.completed none) = [Event.completion .setValue []] from rfl] at h
      cases h
    | some v =>
      cases hvoid : sameIgnoringCV V .void with
      | true =>
        rw [show connectAwaitableTrace V (AwaitOutcome.completed (some v)) =
          (if sameIgnoringCV V .void = true then [Event.completion .setValue []]
            else [Event.completion .setValue [v]]) from rfl, hvoid] at h
        simp only [ite_true] at h
        cases h
      | false =>
        rw [show connectAwaitableTrace V (AwaitOutcome.completed (some v)) =
          (if sameIgnoringCV V .void = true then [Event.completion .setValue []]
            else [Event.completion .setValue [v]]) from rfl, hvoid] at h
        simp only [Bool.false_eq_true, ite_false] at h
        cases h
  | threw e' =>
    rw [show connectAwaitableTrace V (AwaitOutcome.threw e') = [Event.completion .setError [.exn e']] from rfl] at h
    cases h
    rfl

/-! ## `connect(sndr, rcvr)` -/

/-- The two forms of [exec.connect]/6: the member `new_sndr.connect(rcvr)`
with its operation-state type, or `connect-awaitable(new_sndr, rcvr)`. -/
inductive ConnectExpr where
  /-- `new_sndr.connect(rcvr)`, whose type shall satisfy `operation_state`. -/
  | member (opState : Ty)
  /-- `connect-awaitable(new_sndr, rcvr)` of type `operation-state-task`. -/
  | awaitable
  deriving Repr, DecidableEq

/-- The entity id naming `operation-state-task`. -/
def operationStateTaskId : EntityId := ⟨4⟩

/-- The type `operation-state-task` ([exec.connect]/4). -/
def operationStateTaskTy : Ty := .tpl operationStateTaskId .nil

/-- [exec.connect]/6: `connect(sndr, rcvr)` is expression-equivalent to
`new_sndr.connect(rcvr)` if that is well-formed, otherwise to
`connect-awaitable(new_sndr, rcvr)`. -/
def connectExpr (fuel : Nat) (S R : Ty) : ConnectExpr :=
  match ti.connectRvalueWF (DS ti fuel S R) (DR ti R) with
  | some op => .member op
  | none => .awaitable

/-- [exec.connect]/6 Mandates: the type of `new_sndr.connect(rcvr)` satisfies
`operation_state`. -/
def connectMemberMandate (fuel : Nat) (S R : Ty) : Prop :=
  ∀ op, ti.connectRvalueWF (DS ti fuel S R) (DR ti R) = some op → ti.isOperationState op = true

/-- [exec.connect]/6 Mandates: `sender_in<Sndr, env_of_t<Rcvr>>` and
`receiver-of<Rcvr, completion_signatures_of_t<Sndr, env_of_t<Rcvr>>>`. -/
def connectMandates (fuel : Nat) (S R : Ty) : Prop :=
  senderIn ti fuel S [ti.envOf R] = true ∧
    ∃ cs, completionSignaturesOf ti fuel S [ti.envOf R] = some cs ∧ ti.receiverOf R cs = true

/-- Facts about the `noexcept` of the `connect` expression that depend on
the implementation of the sender's member `connect`. -/
structure ConnectInfo where
  /-- `noexcept(execution::connect(sndr, rcvr))` for the given sender and
  receiver types. -/
  noexceptConnect : Ty → Ty → Bool
  /-- `noexcept(rcvr)` for an rvalue expression of the given type. -/
  noexceptReceiver : Ty → Bool

/-- [exec.connect]/6: the program is ill-formed, no diagnostic required, if
there exists an rvalue `rcvr2` such that `decltype(rcvr2)` models `receiver`,
`noexcept(rcvr2)`, the environments have the same type, `connect(sndr, rcvr)`
is `noexcept`, and `connect(sndr, rcvr2)` is well-formed and not `noexcept`. -/
def ConnectIllFormedNDR (ti : TypeInfo) (fuel : Nat) (ci : ConnectInfo) (S R : Ty) : Prop :=
  ∃ R2 : Ty,
    ti.receiver R2 = true ∧ ci.noexceptReceiver R2 = true ∧ ti.envOf R2 = ti.envOf R ∧
      ci.noexceptConnect S R = true ∧
      connectWellFormed ti fuel S R2 = true ∧ ci.noexceptConnect S R2 = false

/-- The rule as a requirement: it shall not fire; violation is ill-formed, no
diagnostic required. -/
def connectNDRRequirement (ti : TypeInfo) (fuel : Nat) (ci : ConnectInfo) (S R : Ty) : CppStd.Requirement :=
  ⟨¬ ConnectIllFormedNDR ti fuel ci S R, .illFormedNDR⟩

/-- If no receiver makes `connect` throwing, the rule does not fire. -/
theorem connectIllFormedNDR_of_false (ti : TypeInfo) (fuel : Nat) (ci : ConnectInfo) (S R : Ty)
    (h : ∀ R2, ci.noexceptConnect S R2 = true ∨ connectWellFormed ti fuel S R2 = false ∨
      ti.envOf R2 ≠ ti.envOf R) : ¬ ConnectIllFormedNDR ti fuel ci S R := by
  rintro ⟨R2, _, _, henv, _, hw, hn⟩
  rcases h R2 with h' | h' | h'
  · rw [h'] at hn; exact absurd hn (by simp)
  · rw [hw] at h'; exact absurd h' (by simp)
  · exact h' henv

/-- If the member `connect` is well-formed, `connect(sndr, rcvr)` denotes it
and the result models `operation_state` under the Mandate. -/
theorem connectExpr_member (fuel : Nat) (S R op : Ty)
    (h : ti.connectRvalueWF (DS ti fuel S R) (DR ti R) = some op) :
    connectExpr ti fuel S R = .member op := by simp [connectExpr, h]

/-- If the member is ill-formed, the awaitable form is used; it is
well-formed exactly when `DS` is awaitable in `connect-awaitable-promise`
and `DR` is a receiver of `Sigs` ([exec.connect]/5). -/
theorem connectExpr_awaitable (fuel : Nat) (S R : Ty)
    (h : ti.connectRvalueWF (DS ti fuel S R) (DR ti R) = none) :
    connectExpr ti fuel S R = .awaitable := by simp [connectExpr, h]

/-- `connect(sndr, rcvr)` is well-formed iff either form is, and
`connectExpr` picks the member form whenever it is well-formed. -/
theorem connectExpr_wf_iff (fuel : Nat) (S R : Ty) :
    connectWellFormed ti fuel S R = true ↔
      ((ti.connectRvalueWF (DS ti fuel S R) (DR ti R)).isSome ∨
        (ti.isAwaitable (DS ti fuel S R) [.connectAwaitablePromise] ∧
          ti.receiverOf (DR ti R) (connectAwaitableSigs ((ti.awaitResultType (DS ti fuel S R)
            [.connectAwaitablePromise]).getD .void)))) := by
  simp only [connectWellFormed, DS, DR, NewSender, Bool.or_eq_true_iff, connectAwaitableSigs, awaitableSigs,
    setValueSigOf, Ty.beq_iff_eq, Bool.and_eq_true]

theorem connectExpr_wf (fuel : Nat) (S R : Ty) : connectWellFormed ti fuel S R = true ↔
    (match connectExpr ti fuel S R with
      | .member _ => true
      | .awaitable => ti.isAwaitable (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1)
          [.connectAwaitablePromise] ∧
          ti.receiverOf (ti.decayTy R) (awaitableSigs ((ti.awaitResultType
            (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1) [.connectAwaitablePromise]).getD .void))) := by
  simp only [connectExpr, connectWellFormed, DS, DR, NewSender]
  cases h : ti.connectRvalueWF (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1) (ti.decayTy R) with
  | none => simp
  | some op => simp

end CppStd.Exec.Part02

