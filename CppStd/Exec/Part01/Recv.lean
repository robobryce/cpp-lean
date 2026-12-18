import CppStd.Exec.Part01.Syn

/-!
# [exec.recv] Receivers, [exec.opstate] Operation states, and [execution.syn] execution
-/

namespace CppStd.Exec.Part01

/-! ## The caller of an asynchronous operation ([exec.async.ops]/4) -/

/-- [exec.async.ops]/4: the caller of an asynchronous operation is its parent operation or
the function that created it. -/
inductive Caller where
  /-- the parent operation, for a child operation -/
  | parentOperation (p : OperationRef)
  /-- the function that created the operation -/
  | creatingFunction

/-- [exec.async.ops]/4: an asynchronous operation has an associated environment, a queryable
object representing the execution-time properties of its caller. -/
def OperationState.environment (op : OperationState) : Env := op.rcvr.env

/-- The environment of an operation state is that of its receiver, and is queryable through the
receiver ([exec.get.env]). -/
theorem OperationState.environment_env (op : OperationState) : op.env = op.environment := rfl

theorem OperationState.environment_getEnv (op : OperationState) :
    getEnv op.rcvr.queryable = Res.pure op.environment := getEnv_receiver op.rcvr

/-- [exec.async.ops]/4: the caller of a child operation is its parent operation
(`ChildCompletesBeforeParent parentOf child`). -/
def Caller.ofChild (parentOf : OperationRef → Option OperationRef) (child : OperationRef)
    (_h : parentOf child = some parent) : Caller := .parentOperation parent

/-! ## Receiver concepts ([exec.recv.concepts]) -/

/-- [exec.recv.concepts]/1: the `receiver` concept. `Rcvr` is modelled by a receiver value
`rcvr` of type `ty`; the concept's type requirements are predicates on the type. -/
structure ModelsReceiver (hasReceiverConcept : Ty → Bool) (destructible : Ty → Bool)
    (moveConstructible : Ty → Bool) (constructibleFromSelf : Ty → Bool)
    (noexceptMoveConstructible : Ty → Bool) (rcvr : Receiver) (ty : Ty) : Prop where
  /-- `derived_from<typename remove_cvref_t<Rcvr>::receiver_concept, receiver_tag>` -/
  conceptTag : hasReceiverConcept ty.removeCVRef = true
  /-- `{ get_env(rcvr) } -> queryable` -/
  getEnv : ModelsQueryable destructible rcvr.queryable
  /-- `move_constructible<remove_cvref_t<Rcvr>>` -/
  moveConstructible : moveConstructible ty.removeCVRef = true
  /-- `constructible_from<remove_cvref_t<Rcvr>, Rcvr>` -/
  constructibleFromSelf : constructibleFromSelf ty.removeCVRef = true
  /-- `is_nothrow_move_constructible_v<remove_cvref_t<Rcvr>>` -/
  nothrowMovable : noexceptMoveConstructible ty.removeCVRef = true

/-- [exec.recv.concepts]/2: class types marked `final` do not model `receiver`. -/
theorem ModelsReceiver.not_final {hasReceiverConcept : Ty → Bool} {destructible : Ty → Bool}
    {moveConstructible : Ty → Bool} {constructibleFromSelf : Ty → Bool} {noexceptMoveConstructible : Ty → Bool}
    {rcvr : Receiver} {ty : Ty} (final : Ty → Bool) (hfinal : final ty.removeCVRef = true)
    (h : final ty.removeCVRef = true → hasReceiverConcept ty.removeCVRef = false) :
    ¬ ModelsReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty := by
  intro hm
  rw [hfinal] at h
  refine absurd hm.conceptTag (fun hcc => ?_)
  rw [hcc] at h
  exact Bool.noConfusion (h rfl)

/-- [exec.recv.concepts]/1: the exposition-only concept `valid-completion-for<Signature, Rcvr>`:
the completion function for `Signature` is callable on `Rcvr`. -/
def ValidCompletionFor (sig : CompletionSig) (rcvr : Receiver) : Prop :=
  (sig.tag = .setValue → (rcvr.valueHandler (List.replicate sig.args.length default)).exitsWithException = false) ∧
    (sig.tag = .setError → (rcvr.errorHandler default).exitsWithException = false) ∧
    (sig.tag = .setStopped → rcvr.stoppedHandler.exitsWithException = false)

/-- [exec.recv.concepts]/1: the exposition-only concept `has-completions<Rcvr, Completions>`. -/
def HasCompletions (rcvr : Receiver) (cs : CompletionSignatures) : Prop :=
  ∀ sig ∈ cs.sigs, ValidCompletionFor sig rcvr

/-- [exec.recv.concepts]/1: the exposition-only concept `receiver-of<Rcvr, Completions>`. -/
def ModelsReceiverOf (hasReceiverConcept : Ty → Bool) (destructible : Ty → Bool)
    (moveConstructible : Ty → Bool) (constructibleFromSelf : Ty → Bool)
    (noexceptMoveConstructible : Ty → Bool) (rcvr : Receiver) (ty : Ty) (cs : CompletionSignatures) : Prop :=
  ModelsReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty ∧
    HasCompletions rcvr cs

/-- A receiver whose handlers never throw has every completion in any signature set. -/
theorem hasCompletions_of_noThrow (rcvr : Receiver) (cs : CompletionSignatures)
    (hv : ∀ args, (rcvr.valueHandler args).exitsWithException = false)
    (he : ∀ e, (rcvr.errorHandler e).exitsWithException = false)
    (hs : rcvr.stoppedHandler.exitsWithException = false) :
    HasCompletions rcvr cs := by
  intro sig _
  exact ⟨fun h => hv _, fun h => he _, fun h => hs⟩

/-- [exec.recv.concepts]/1: `receiver_of<Sndr, Rcvr>`: `Rcvr` is a receiver of every
completion signature of `Sndr` in `Rcvr`'s environment. -/
def ModelsReceiverOfSender (hasReceiverConcept : Ty → Bool) (destructible : Ty → Bool)
    (moveConstructible : Ty → Bool) (constructibleFromSelf : Ty → Bool)
    (noexceptMoveConstructible : Ty → Bool) (rcvr : Receiver) (ty : Ty) (sndr : Sender) : Prop :=
  ModelsReceiverOf hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty
    (sndr.signaturesIn rcvr.env)

/-- A non-throwing receiver is a `receiver_of` any sender. -/
theorem modelsReceiverOfSender_of_noThrow (hasReceiverConcept : Ty → Bool) (destructible : Ty → Bool)
    (moveConstructible : Ty → Bool) (constructibleFromSelf : Ty → Bool)
    (noexceptMoveConstructible : Ty → Bool) (rcvr : Receiver) (ty : Ty) (sndr : Sender)
    (hm : ModelsReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty)
    (hv : ∀ args, (rcvr.valueHandler args).exitsWithException = false)
    (he : ∀ e, (rcvr.errorHandler e).exitsWithException = false)
    (hs : rcvr.stoppedHandler.exitsWithException = false) :
    ModelsReceiverOfSender hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty sndr :=
  ⟨hm, hasCompletions_of_noThrow rcvr _ hv he hs⟩

/-- [exec.recv.concepts]/3: the stop token of a receiver's environment remains valid for the
duration of the asynchronous operation. -/
def StopTokenValidForOperation (rcvr : Receiver) (tokenValid : StopToken → Prop) : Prop :=
  tokenValid (Option.getD ((getStopToken rcvr.env).value? >>= (·.asStopToken)) neverStopToken)

/-- A never-stoppable token is valid throughout any operation. -/
theorem stopTokenValidForOperation_never (rcvr : Receiver)
    (htoken : (getStopToken rcvr.env).value? >>= (·.asStopToken) = some neverStopToken)
    (tokenValid : StopToken → Prop) (h : tokenValid neverStopToken) :
    StopTokenValidForOperation rcvr tokenValid := by
  simp only [StopTokenValidForOperation, htoken]
  exact h

/-- [exec.recv.concepts]/4: the `inlinable_receiver<Rcvr, ChildOp>` concept. -/
def InlinableReceiver (hasReceiverConcept : Ty → Bool) (destructible : Ty → Bool)
    (moveConstructible : Ty → Bool) (constructibleFromSelf : Ty → Bool)
    (noexceptMoveConstructible : Ty → Bool) (rcvr : Receiver) (ty : Ty)
    (makeReceiverFor : OperationState → Res Receiver) (childOp : OperationState) : Prop :=
  ModelsReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty ∧
    (makeReceiverFor childOp).wellFormed = true ∧
      ∀ rcvr', makeReceiverFor childOp = Res.pure rcvr' → rcvr' = rcvr

/-- `inlinable_receiver` implies `receiver`. -/
theorem InlinableReceiver.receiver {hasReceiverConcept : Ty → Bool} {destructible : Ty → Bool}
    {moveConstructible : Ty → Bool} {constructibleFromSelf : Ty → Bool} {noexceptMoveConstructible : Ty → Bool}
    {rcvr : Receiver} {ty : Ty} {makeReceiverFor : OperationState → Res Receiver} {childOp : OperationState}
    (h : InlinableReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty makeReceiverFor childOp) :
    ModelsReceiver hasReceiverConcept destructible moveConstructible constructibleFromSelf noexceptMoveConstructible rcvr ty := h.1

/-- [exec.recv.concepts]/5: `Oₙ` is transitively constructed from `O₀` if it has the same
type and each object in the chain was initialized by decay-copying a reference to the previous
one. -/
inductive TransitivelyConstructed {α : Type} (tyOf : α → Ty) (decayCopyOf : α → α → Prop) : α → α → Prop where
  | base (o : α) : TransitivelyConstructed tyOf decayCopyOf o o
  | step {o₁ o' o₂ : α} : TransitivelyConstructed tyOf decayCopyOf o₁ o' → decayCopyOf o' o₂ →
      tyOf o₂ = tyOf o₁ → TransitivelyConstructed tyOf decayCopyOf o₁ o₂

theorem TransitivelyConstructed.sameType {α : Type} {tyOf : α → Ty} {decayCopyOf : α → α → Prop} {o₁ o₂ : α}
    (h : TransitivelyConstructed tyOf decayCopyOf o₁ o₂) : tyOf o₂ = tyOf o₁ := by
  induction h with
  | base => rfl
  | step _ _ hty => exact hty

/-- [exec.recv.concepts]/6: `connect(sndr, rcvr)` inlines `rcvr` if the lifetimes of all
objects transitively constructed from `rcvr` end within the evaluation. -/
def ConnectInlinesReceiver (sndr : Sender) (rcvr : Receiver)
    (constructedFrom : OperationState → List Receiver) (lifetimeEnds : Receiver → Prop) : Prop :=
  ∀ r ∈ constructedFrom (sndr.connect rcvr), lifetimeEnds r

/-- A `connect` that constructs nothing from the receiver inlines it. -/
theorem connectInlinesReceiver_of_nil (sndr : Sender) (rcvr : Receiver)
    (constructedFrom : OperationState → List Receiver)
    (h : constructedFrom (sndr.connect rcvr) = []) : ConnectInlinesReceiver sndr rcvr constructedFrom (fun _ => False) := by
  intro r hr
  rw [h] at hr
  cases hr

/-! ## Completion functions ([exec.set.value], [exec.set.error], [exec.set.stopped]) -/

/-- [exec.set.value]/1: `set_value(rcvr, vs...)` is expression-equivalent to
`MANDATE-NOTHROW(rcvr.set_value(vs...))`; it is ill-formed for an lvalue or const rvalue. -/
def setValue (rcvr : Receiver) (vs : List Value) : Res Unit := mandateNoThrow (rcvr.valueHandler vs)

/-- [exec.set.error]/1: `set_error(rcvr, err)` is expression-equivalent to
`MANDATE-NOTHROW(rcvr.set_error(err))`. -/
def setError (rcvr : Receiver) (err : Value) : Res Unit := mandateNoThrow (rcvr.errorHandler err)

/-- [exec.set.stopped]/1: `set_stopped(rcvr)` is expression-equivalent to
`MANDATE-NOTHROW(rcvr.set_stopped())`. -/
def setStopped (rcvr : Receiver) : Res Unit := mandateNoThrow rcvr.stoppedHandler

/-- The associated completion tags ([exec.set.value]/1, [exec.set.error]/1, [exec.set.stopped]/1). -/
def setValue.tag : CompletionTag := .setValue
def setError.tag : CompletionTag := .setError
def setStopped.tag : CompletionTag := .setStopped

theorem setValue_tag : setValue.tag = CompletionTag.setValue := rfl
theorem setError_tag : setError.tag = CompletionTag.setError := rfl
theorem setStopped_tag : setStopped.tag = CompletionTag.setStopped := rfl

/-- A well-formed, non-throwing result is a value: it is neither ill-formed nor an exit. -/
theorem Res.eq_pure_of_noThrow {α : Type} {r : Res α} (h : r.wellFormed = true) (hn : r.exitsWithException = false) :
    ∃ a : α, r = Res.pure a := by
  cases r with
  | none => exact absurd h (by simp [Res.wellFormed])
  | some e =>
      cases e with
      | ok a => exact ⟨a, rfl⟩
      | error e => exact absurd hn (by simp [Res.exitsWithException])

/-- [exec.set.value]/2: if well-formed, `set_value(rcvr, vs...)` has type `void`. -/
theorem setValue_void (rcvr : Receiver) (vs : List Value) (h : (setValue rcvr vs).wellFormed = true)
    (hn : (setValue rcvr vs).exitsWithException = false) : ∃ u : Unit, setValue rcvr vs = Res.pure u :=
  Res.eq_pure_of_noThrow h hn

/-- [exec.set.error]/2: if well-formed, `set_error(rcvr, err)` has type `void`. -/
theorem setError_void (rcvr : Receiver) (err : Value) (h : (setError rcvr err).wellFormed = true)
    (hn : (setError rcvr err).exitsWithException = false) : ∃ u : Unit, setError rcvr err = Res.pure u :=
  Res.eq_pure_of_noThrow h hn

/-- [exec.set.stopped]/2: if well-formed, `set_stopped(rcvr)` has type `void`. -/
theorem setStopped_void (rcvr : Receiver) (h : (setStopped rcvr).wellFormed = true)
    (hn : (setStopped rcvr).exitsWithException = false) : ∃ u : Unit, setStopped rcvr = Res.pure u :=
  Res.eq_pure_of_noThrow h hn

/-- A throwing completion handler violates the `MANDATE-NOTHROW` of the completion function. -/
theorem setValue_throws (rcvr : Receiver) (vs : List Value) (h : (rcvr.valueHandler vs).exitsWithException = true) :
    ¬ Res.MandateNoThrow (setValue rcvr vs) := by
  intro hm
  simp only [Res.MandateNoThrow, setValue, mandateNoThrow, h] at hm
  exact Bool.noConfusion hm

/-! ## Operation states ([exec.opstate.general], [exec.opstate.start]) -/

/-- [exec.opstate.general]/1: the `operation_state` concept. -/
structure ModelsOperationState (hasOperationStateConcept : Ty → Bool) (o : OperationState) (ty : Ty) : Prop where
  /-- `derived_from<typename O::operation_state_concept, operation_state_tag>` -/
  conceptTag : hasOperationStateConcept ty = true
  /-- `start(o)` is well-formed on an lvalue `o` -/
  start : (o.start).exitsWithException = false

/-- [exec.opstate.general]/2: if an operation state object is destroyed during the lifetime of
its asynchronous operation, the associated asynchronous operation is completed with
`set_stopped`. Its behavior is defined only if `set_stopped` is among the sender's completion
signatures. -/
def DestroyDuringOperationCompletesStopped (sndr : Sender) (rcvr : Receiver) : Prop :=
  (sndr.signaturesIn rcvr.env).countOf .setStopped > 0 →
    OpTrace.behaviorClass [OpEvent.start default, OpEvent.complete .stopped, OpEvent.destroy] = BehaviorClass.defined

/-- Destroying a started operation completes it with `set_stopped`, which is defined when the
receiver accepts a stopped completion. -/
theorem destroyDuringOperation_defined (sndr : Sender) (rcvr : Receiver)
    (_h : (sndr.signaturesIn rcvr.env).countOf .setStopped > 0) :
    DestroyDuringOperationCompletesStopped sndr rcvr := by
  intro _
  exact OpTrace.synchronous_defined .stopped default

/-- [exec.opstate.general]/3: an operation state object may be uniquely referred to by a
`unique_ptr`; `operation_state` types are not required to be `copyable`. -/
def OperationState.uniqueRef (o : OperationState) (key : OperationState → Nat) (refs : List (Nat × OperationState)) : Prop :=
  ∀ p ∈ refs, key p.2 = key o → p.1 = (refs.filter (fun q => key q.2 == key o)).head!.1

/-- [exec.opstate.start]/1: `start(o)` is a start operation; it is ill-formed if `o` is an
rvalue. -/
def StartOperation (o : OperationState) : Res Unit := o.start

/-- [exec.opstate.start]/2: `start` on an operation state whose asynchronous operation has
already been started has undefined behavior ([exec.async.ops]/22). -/
theorem start_twice_undefined' (_o : OperationState) (res : Resource) :
    OpTrace.behaviorClass [OpEvent.start res, OpEvent.start res] = BehaviorClass.undefined :=
  OpTrace.start_twice_undefined res res

/-- [exec.opstate.start]/1: `start` returns before the operation completes; the operation
completes on one of `o`'s completion schedulers ([exec.async.ops]/11). -/
def StartedOnScheduler' (o : OperationState) (t : CompletionTag) (sch : Scheduler) : Prop :=
  sch ∈ o.completionSchedulers t.disposition

/-- [exec.recv.concepts]/7: when a library `connect(sndr, rcvr)` inlines `rcvr`, every glvalue
in the operation's specification that would denote an object transitively constructed from
`rcvr` instead denotes `make_receiver_for(addressof(op))`. -/
def GlvalueDenotesMakeReceiverFor (_sndr : Sender) (rcvr : Receiver) (op : OperationState)
    (tyOf : Receiver → Ty) (decayCopyOf : Receiver → Receiver → Prop)
    (denotes : OperationState → Receiver → Value → Prop)
    (makeReceiverFor : OperationState → Res Receiver) : Prop :=
  ∀ r, TransitivelyConstructed tyOf decayCopyOf rcvr r → ∀ p : Value,
    denotes op r p → (makeReceiverFor op).value? = some r ∧ denotes op r p

/-- A `connect` that inlines the receiver and whose `make_receiver_for` reconstructs it
satisfies [exec.recv.concepts]/7. -/
theorem glvalueDenotesMakeReceiverFor_of_reconstructs (_sndr : Sender) (rcvr : Receiver)
    (op : OperationState) (tyOf : Receiver → Ty) (decayCopyOf : Receiver → Receiver → Prop)
    (denotes : OperationState → Receiver → Value → Prop) (makeReceiverFor : OperationState → Res Receiver)
    (h : makeReceiverFor op = Res.pure rcvr)
    (hcons : ∀ r, TransitivelyConstructed tyOf decayCopyOf rcvr r → r = rcvr) :
    GlvalueDenotesMakeReceiverFor sndr rcvr op tyOf decayCopyOf denotes makeReceiverFor := by
  intro r hr p hdenotes
  rw [hcons r hr] at hdenotes ⊢
  rw [h]
  exact ⟨rfl, hdenotes⟩


/-- [exec.recv.concepts]/9: if `Rcvr` models `inlinable_receiver<StdOp>` it is
implementation-defined whether `connect` inlines `rcvr`; the implementation's choice is
sound only if it inlines a receiver only when the receiver type is inlinable. -/
structure InliningDecision (StdOp : Ty) (inlinable : Ty → Bool) (inlines : Ty → Bool) : Prop where
  /-- soundness: inlining requires `Rcvr` to model `inlinable_receiver<StdOp>` -/
  sound : inlines StdOp = true → inlinable StdOp = true

/-- An implementation may always choose not to inline. -/
theorem InliningDecision.never (StdOp : Ty) (inlinable : Ty → Bool) : InliningDecision StdOp inlinable (fun _ => false) :=
  ⟨fun h => absurd h (by simp)⟩

/-- An implementation that inlines only when the receiver type is inlinable is a sound decision. -/
theorem InliningDecision.of_pred (StdOp : Ty) (inlinable : Ty → Bool) : InliningDecision StdOp inlinable inlinable :=
  ⟨fun h => h⟩

/-- [exec.recv.concepts]/9 (contrapositive): a receiver type that does not model
`inlinable_receiver<StdOp>` is never inlined by a sound implementation. -/
theorem InliningDecision.not_inlines_of_notInlinable {StdOp : Ty} {inlinable : Ty → Bool}
    {inlines : Ty → Bool} (d : InliningDecision StdOp inlinable inlines) (h : inlinable StdOp = false) :
    inlines StdOp = false := by
  cases hb : inlines StdOp with
  | false => rfl
  | true =>
      have hs := d.sound hb
      rw [h] at hs
      exact absurd hs (by simp)
