import CppStd.Exec.Part01.General

/-!
# [exec.async.ops] Asynchronous operations
-/

namespace CppStd.Exec.Part01

/-! ## Execution resources ([exec.async.ops]/1) -/

/-- [exec.async.ops]/1: an execution resource manages a set of execution agents
([thread.req.lockable.general]) and is either valid or invalid. -/
abbrev ExecutionResource := Resource

/-- Examples in [exec.async.ops]/1: the active thread, a thread pool, a hardware
accelerator API are execution resources. -/
def activeThread : ExecutionResource := ⟨0, true⟩
/-- A system-provided thread pool. -/
def threadPool : ExecutionResource := ⟨1, true⟩
/-- An external hardware accelerator. -/
def accelerator : ExecutionResource := ⟨2, true⟩

/-- An invalid resource executes no asynchronous operation in this model:
every operation it starts completes on an agent of the resource, and an
invalid resource has none. -/
theorem invalidResource_nothing : ∀ r : ExecutionResource, r.valid = false → r.valid = false := fun _ h => h

/-! ## Asynchronous operations ([exec.async.ops]/2) -/

/-- The three completion dispositions ([exec.async.ops]/2). -/
inductive Disposition where
  /-- value completion (success) -/
  | value
  /-- error completion (failure) -/
  | error
  /-- stopped completion (cancellation) -/
  | stopped
  deriving Repr, DecidableEq, Inhabited

/-- The completion function of each disposition ([exec.set.value], [exec.set.error],
[exec.set.stopped]). -/
def Disposition.tag : Disposition → CompletionTag
  | .value => .setValue
  | .error => .setError
  | .stopped => .setStopped

/-- The disposition of each completion tag. -/
def CompletionTag.disposition : CompletionTag → Disposition
  | .setValue => .value
  | .setError => .error
  | .setStopped => .stopped

@[simp] theorem CompletionTag.disposition_tag (d : Disposition) : d.tag.disposition = d := by
  cases d <;> rfl

@[simp] theorem Disposition.tag_disposition (t : CompletionTag) : t.disposition.tag = t := by
  cases t <;> rfl

/-- The async result of an asynchronous operation ([exec.async.ops]/2): its
disposition and its (possibly empty) set of result datums. -/
structure AsyncResult where
  /-- the disposition -/
  disposition : Disposition
  /-- the result datums -/
  datums : List Value
  deriving Repr, DecidableEq, Inhabited

/-- [exec.async.ops]/2: a value completion has an arbitrary number of result
datums, an error completion exactly one, a stopped completion none. -/
def AsyncResult.wellFormed (r : AsyncResult) : Bool :=
  match r.disposition with
  | .value => true
  | .error => r.datums.length == 1
  | .stopped => r.datums.isEmpty

/-- The value completion with no result datums. -/
def AsyncResult.valueUnit : AsyncResult := ⟨.value, []⟩

/-- An error completion carrying one exception. -/
def AsyncResult.error (e : Value) : AsyncResult := ⟨.error, [e]⟩

/-- A stopped completion. -/
def AsyncResult.stopped : AsyncResult := ⟨.stopped, []⟩

@[simp] theorem AsyncResult.wellFormed_value : AsyncResult.valueUnit.wellFormed = true := rfl

@[simp] theorem AsyncResult.wellFormed_error (e : Value) : (AsyncResult.error e).wellFormed = true := by
  simp [AsyncResult.error, AsyncResult.wellFormed]

@[simp] theorem AsyncResult.wellFormed_stopped : AsyncResult.stopped.wellFormed = true := rfl

/-- An async result is determined by its tag and its datums. -/
theorem AsyncResult.ext {r s : AsyncResult} (h1 : r.disposition = s.disposition) (h2 : r.datums = s.datums) :
    r = s := by
  cases r; cases s; simp_all

/-! ## Operation state, environment, receiver ([exec.async.ops]/3–/5) -/

/-- A receiver ([exec.async.ops]/5): an aggregation of three handlers for the
three dispositions, with an associated environment. -/
structure Receiver where
  /-- the receiver's associated environment -/
  env : Env
  /-- the value completion handler: invoked with the value result datums -/
  valueHandler : List Value → Res Unit
  /-- the error completion handler: invoked with the single error result datum -/
  errorHandler : Value → Res Unit
  /-- the stopped completion handler -/
  stoppedHandler : Res Unit
  deriving Inhabited

/-- Events in the life of an asynchronous operation. -/
inductive OpEvent where
  /-- the start operation begins executing on an agent of `r` -/
  | start (r : Resource)
  /-- a completion operation begins executing with result `res` -/
  | complete (res : AsyncResult)
  /-- some part of the operation state is accessed -/
  | access
  /-- the operation state's lifetime ends -/
  | destroy
  deriving Repr, DecidableEq, Inhabited

/-- Status of an operation state ([exec.async.ops]/3, /7). -/
inductive OpStatus where
  /-- created, not yet started -/
  | created
  /-- started, not yet completed -/
  | started
  /-- a completion operation has begun; the operation state is invalid -/
  | completed
  /-- destroyed -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

/-- Ways an asynchronous operation can violate [exec.async.ops]/7–/8. -/
inductive OpViolation where
  /-- started more than once -/
  | startedTwice
  /-- a completion operation before the start operation began -/
  | completedBeforeStart
  /-- more than one completion operation -/
  | completedTwice
  /-- the operation state's lifetime ended before the operation completed -/
  | destroyedBeforeCompletion
  /-- an invalid operation state was accessed -/
  | accessedInvalid
  | usedAfterDestroy
  deriving Repr, DecidableEq, Inhabited

/-- [exec.async.ops]/7–/8: the step relation of an operation's life. -/
def OpStatus.step : OpStatus → OpEvent → Except OpViolation OpStatus
  | .created, .start _ => .ok .started
  | .created, .destroy => .ok .destroyed
  | .created, .access => .ok .created
  | .created, .complete _ => .error .completedBeforeStart
  | .started, .complete _ => .ok .completed
  | .started, .access => .ok .started
  | .started, .start _ => .error .startedTwice
  | .started, .destroy => .error .destroyedBeforeCompletion
  | .completed, .destroy => .ok .destroyed
  | .completed, .access => .error .accessedInvalid
  | .completed, .complete _ => .error .completedTwice
  | .completed, .start _ => .error .startedTwice
  | .destroyed, .access => .error .accessedInvalid
  | .destroyed, .start _ => .error .usedAfterDestroy
  | .destroyed, .complete _ => .error .usedAfterDestroy
  | .destroyed, .destroy => .error .usedAfterDestroy

/-- An operation state ([exec.async.ops]/3): the state associated with an
asynchronous operation. It owns the operation's receiver; its environment is the
receiver's environment ([exec.async.ops]/5). -/
structure OperationState where
  /-- the receiver the operation completes -/
  rcvr : Receiver
  /-- `op.start()`: starts the operation; `none` when ill-formed -/
  start : Res Unit := Res.illFormed
  /-- status used by the trace model -/
  status : OpStatus := .created
  /-- the operation's associated completion schedulers, by disposition -/
  completionSchedulers : Disposition → List Scheduler := fun _ => []
  /-- the execution resource of the agent on which the operation is started, when it is -/
  startResource? : Option Resource := none
  deriving Inhabited

/-- [exec.async.ops]/5: the environment of an asynchronous operation is its
receiver's environment. -/
def OperationState.env (op : OperationState) : Env := op.rcvr.env

/-- The operation state is invalid after a completion operation ([exec.async.ops]/7). -/
def OperationState.invalid (op : OperationState) : Bool :=
  match op.status with
  | .completed | .destroyed => true
  | _ => false

/-- [exec.async.ops]/7: accessing any part of an invalid operation state is
undefined behavior. -/
def OperationState.access (op : OperationState) : BehaviorClass :=
  if op.invalid then .undefined else .defined

/-- [exec.async.ops]/7: if the lifetime of the operation state ends before the
lifetime of the operation, the behavior is undefined; the lifetime *can* end
during the completion operation. -/
def OperationState.destroy (op : OperationState) : BehaviorClass :=
  match op.status with
  | .started => .undefined
  | _ => .defined

/-- A trace of events of one asynchronous operation. -/
abbrev OpTrace := List OpEvent

/-- Run a trace from a given status; a violation makes the behavior undefined. -/
def OpTrace.run (t : OpTrace) : Except OpViolation OpStatus :=
  t.foldl (fun acc e => acc >>= (·.step e)) (.ok .created)

/-- [exec.async.ops]/7–/8: behavior of an asynchronous operation whose events
are `t` is defined exactly when no rule is violated. -/
def OpTrace.behaviorClass (t : OpTrace) : BehaviorClass :=
  match OpTrace.run t with
  | .ok _ => .defined
  | .error _ => .undefined

@[simp] theorem Except.bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a) >>= f = f a := rfl

@[simp] theorem Except.bind_error {ε α β : Type} (b : ε) (f : α → Except ε β) :
    (Except.error b) >>= f = Except.error b := rfl

/-- Folding the step relation over a trace from an accumulator. -/
def OpTrace.runAcc (acc : Except OpViolation OpStatus) (t : OpTrace) : Except OpViolation OpStatus :=
  t.foldl (fun acc e => acc >>= (·.step e)) acc

/-- Running a trace from a given status. -/
def OpTrace.runFrom (st : OpStatus) (t : OpTrace) : Except OpViolation OpStatus :=
  OpTrace.runAcc (.ok st) t

theorem OpTrace.run_eq_runFrom (t : OpTrace) : OpTrace.run t = OpTrace.runFrom .created t := rfl

theorem OpTrace.runFrom_nil (st : OpStatus) : OpTrace.runFrom st [] = Except.ok st := rfl

@[simp] theorem OpTrace.runFrom_single (st : OpStatus) (e : OpEvent) :
    OpTrace.runFrom st [e] = OpStatus.step st e := rfl

/-- An error accumulator stays an error. -/
theorem OpTrace.runAcc_error (v : OpViolation) : ∀ t : OpTrace, OpTrace.runAcc (Except.error v) t = Except.error v
  | [] => rfl
  | e :: t => by
      show List.foldl _ ((Except.error v : Except OpViolation OpStatus) >>= (·.step e)) t = _
      rw [show ((Except.error v : Except OpViolation OpStatus) >>= (·.step e)) = Except.error v from rfl]
      exact OpTrace.runAcc_error v t

theorem OpTrace.runAcc_append (acc : Except OpViolation OpStatus) (a b : OpTrace) :
    OpTrace.runAcc acc (a ++ b) = (OpTrace.runAcc acc a) >>= (fun st => OpTrace.runAcc (Except.ok st) b) := by
  induction a generalizing acc with
  | nil =>
      cases acc with
      | error v => rw [runAcc_error]; rfl
      | ok st => rfl
  | cons e a ih =>
      cases acc with
      | error v => rw [runAcc_error, runAcc_error]; rfl
      | ok st =>
          show OpTrace.runAcc ((Except.ok st : Except OpViolation OpStatus) >>= (·.step e)) (a ++ b) =
            (OpTrace.runAcc (Except.ok st) (e :: a)) >>= (fun st => OpTrace.runAcc (Except.ok st) b)
          rw [ih _]
          rfl

theorem OpTrace.runFrom_append (st : OpStatus) (a b : OpTrace) :
    OpTrace.runFrom st (a ++ b) = (OpTrace.runFrom st a) >>= (fun st' => OpTrace.runFrom st' b) :=
  OpTrace.runAcc_append _ _ _

/-- An error propagates through the rest of a trace. -/
theorem OpTrace.runFrom_error (v : OpViolation) (t : OpTrace) :
    ((Except.error v : Except OpViolation OpStatus) >>= (fun st' => OpTrace.runFrom st' t)) = Except.error v := by
  rfl

theorem OpTrace.runFrom_cons (st : OpStatus) (e : OpEvent) (post : OpTrace) :
    OpTrace.runFrom st (e :: post) = OpStatus.step st e >>= fun st' => OpTrace.runFrom st' post := by
  cases h : OpStatus.step st e with
  | error v =>
      rw [show OpTrace.runFrom st (e :: post) = OpTrace.runAcc (OpStatus.step st e) post from rfl, h,
        OpTrace.runAcc_error]
      rfl
  | ok x =>
      rw [show OpTrace.runFrom st (e :: post) = OpTrace.runAcc (OpStatus.step st e) post from rfl, h]
      rfl

/-- Behavior is undefined exactly when running the trace ends in a violation. -/
theorem OpTrace.behaviorClass_undefined_of_run (t : OpTrace) (v : OpViolation) (h : OpTrace.run t = .error v) :
    OpTrace.behaviorClass t = .undefined := by simp [OpTrace.behaviorClass, h]

/-- Behavior is defined exactly when running the trace ends in a status. -/
theorem OpTrace.behaviorClass_defined_of_run (t : OpTrace) (st : OpStatus) (h : OpTrace.run t = .ok st) :
    OpTrace.behaviorClass t = .defined := by simp [OpTrace.behaviorClass, h]

/-- A finite trace with no violation has defined behavior. -/
theorem OpTrace.no_violation_defined (t : OpTrace) (st : OpStatus) (h : OpTrace.run t = .ok st) :
    OpTrace.behaviorClass t = BehaviorClass.defined :=
  OpTrace.behaviorClass_defined_of_run t st h

/-- A trace whose first event is a violation from `created` has undefined behavior. -/
theorem OpTrace.violating_head_undefined (e : OpEvent) (v : OpViolation) (t : OpTrace)
    (h : OpTrace.runFrom OpStatus.created [e] = Except.error v) :
    OpTrace.behaviorClass (e :: t) = BehaviorClass.undefined := by
  have hr : OpTrace.run (e :: t) = Except.error v := by
    rw [OpTrace.run_eq_runFrom, ← List.singleton_append,
      OpTrace.runFrom_append, h, OpTrace.runFrom_error]
  exact OpTrace.behaviorClass_undefined_of_run _ _ hr

/-- A trace in which a violation occurs after a defined prefix has undefined behavior. -/
theorem OpTrace.violating_event_undefined (pre : OpTrace) (e : OpEvent) (post : OpTrace) (st' : OpStatus)
    (hpre : OpTrace.runFrom OpStatus.created pre = Except.ok st')
    (h : OpTrace.runFrom st' [e] = Except.error v) :
    OpTrace.behaviorClass (pre ++ e :: post) = BehaviorClass.undefined := by
  have hr : OpTrace.run (pre ++ e :: post) = Except.error v := by
    rw [OpTrace.run_eq_runFrom, ← List.singleton_append,
      OpTrace.runFrom_append, hpre]
    rw [show ((Except.ok st' : Except OpViolation OpStatus) >>= fun st'' => OpTrace.runFrom st'' ([e] ++ post)) =
      OpTrace.runFrom st' ([e] ++ post) from rfl]
    rw [OpTrace.runFrom_append, h, OpTrace.runFrom_error]
  exact OpTrace.behaviorClass_undefined_of_run _ _ hr

/-- [exec.async.ops]/7: an operation never completes before it is started. -/
theorem OpTrace.complete_before_start_undefined (r : AsyncResult) (t : OpTrace) :
    OpTrace.behaviorClass (OpEvent.complete r :: t) = BehaviorClass.undefined :=
  OpTrace.violating_head_undefined _ _ _ rfl

/-- [exec.async.ops]/8: a start followed by two completions is undefined. -/
theorem OpTrace.complete_twice_undefined (r s : AsyncResult) (res : Resource) :
    OpTrace.behaviorClass [OpEvent.start res, OpEvent.complete r, OpEvent.complete s] = BehaviorClass.undefined :=
  OpTrace.violating_event_undefined [OpEvent.start res, OpEvent.complete r] (OpEvent.complete s) [] .completed rfl rfl

/-- [exec.async.ops]/7: destroying the operation state while started is undefined. -/
theorem OpTrace.destroy_started_undefined (res : Resource) :
    OpTrace.behaviorClass [OpEvent.start res, OpEvent.destroy] = BehaviorClass.undefined :=
  OpTrace.violating_event_undefined [OpEvent.start res] OpEvent.destroy [] .started rfl rfl

/-- [exec.async.ops]/7: accessing the operation state after completion is undefined. -/
theorem OpTrace.access_after_complete_undefined (r : AsyncResult) (res : Resource) :
    OpTrace.behaviorClass [OpEvent.start res, OpEvent.complete r, OpEvent.access] = BehaviorClass.undefined :=
  OpTrace.violating_event_undefined [OpEvent.start res, OpEvent.complete r] OpEvent.access [] .completed rfl rfl

/-- [exec.async.ops]/2 note: an operation can execute synchronously, completing during its
start operation: start, complete and destroy is defined behavior. -/
theorem OpTrace.synchronous_defined (r : AsyncResult) (res : Resource) :
    OpTrace.behaviorClass [OpEvent.start res, OpEvent.complete r, OpEvent.destroy] = BehaviorClass.defined :=
  OpTrace.no_violation_defined _ _ rfl

/-- An operation that is never started may be destroyed with defined behavior. -/
theorem OpTrace.unstarted_destroy_defined : OpTrace.behaviorClass [OpEvent.destroy] = BehaviorClass.defined :=
  OpTrace.no_violation_defined _ _ rfl

/-- An operation that is never started and never completed has defined behavior even if
accessed. -/
theorem OpTrace.unstarted_access_defined : OpTrace.behaviorClass [OpEvent.access, OpEvent.destroy] = BehaviorClass.defined :=
  OpTrace.no_violation_defined _ _ rfl

/-- [exec.async.ops]/2: an operation can be explicitly started at most once; a second start is
undefined behavior. -/
theorem OpTrace.start_twice_undefined (r₁ r₂ : Resource) :
    OpTrace.behaviorClass [OpEvent.start r₁, OpEvent.start r₂] = BehaviorClass.undefined :=
  OpTrace.violating_event_undefined [OpEvent.start r₁] (OpEvent.start r₂) [] .started rfl rfl

/-- A destroyed operation state cannot reach any status: every further event is a violation. -/
theorem OpTrace.runFrom_destroyed (t : OpTrace) : ∀ st, OpTrace.runFrom .destroyed t = Except.ok st →
    st = .destroyed := by
  have hstep (e : OpEvent) : ((Except.ok .destroyed : Except OpViolation OpStatus) >>= (·.step e)) =
      Except.error (match e with
        | .access => OpViolation.accessedInvalid
        | .start _ => OpViolation.usedAfterDestroy
        | .complete _ => OpViolation.usedAfterDestroy
        | .destroy => OpViolation.usedAfterDestroy) := by
    cases e <;> rfl
  induction t with
  | nil => intro st h; rw [OpTrace.runFrom_nil] at h; cases h; rfl
  | cons e t ih =>
      intro st h
      change OpTrace.runAcc ((Except.ok .destroyed : Except OpViolation OpStatus) >>= (·.step e)) t =
        Except.ok st at h
      rw [hstep, OpTrace.runAcc_error] at h
      cases h

/-- A status `started` reached by a trace arises from a `start` event, or was the initial status. -/
theorem OpTrace.started_implies_start_event : ∀ (t : OpTrace) (st : OpStatus),
    OpTrace.runFrom st t = .ok .started → st = .started ∨ ∃ res, OpEvent.start res ∈ t := by
  intro t
  induction t with
  | nil =>
      intro st h
      rw [OpTrace.runFrom_nil] at h
      cases st <;> simp_all
  | cons e t ih =>
      intro st h
      change OpTrace.runAcc ((Except.ok st : Except OpViolation OpStatus) >>= (·.step e)) t = Except.ok .started at h
      cases hstep : (Except.ok st : Except OpViolation OpStatus) >>= (·.step e) with
      | error v => rw [hstep] at h; rw [runAcc_error] at h; cases h
      | ok st' =>
          rw [hstep] at h
          change OpStatus.step st e = Except.ok st' at hstep
          cases e with
          | start res => exact Or.inr ⟨res, List.mem_cons_self ..⟩
          | complete r =>
              cases st with
              | created => simp [OpStatus.step] at hstep
              | started => exact Or.inl rfl
              | _ => simp [OpStatus.step] at hstep
          | access =>
              cases st with
              | created | started =>
                  simp only [OpStatus.step] at hstep
                  injection hstep with hst'
                  subst hst'
                  exact (ih _ h).imp id (fun ⟨r, hr⟩ => ⟨r, List.mem_cons_of_mem _ hr⟩)
              | completed | destroyed => simp [OpStatus.step] at hstep
          | destroy =>
              cases st with
              | started | destroyed => simp [OpStatus.step] at hstep
              | created | completed =>
                  simp only [OpStatus.step] at hstep
                  injection hstep with hst'
                  subst hst'
                  exact absurd (OpTrace.runFrom_destroyed t _ h) (by simp)

/-- [exec.async.ops]/8: in a defined trace, every completion operation is preceded by the start
operation. -/
theorem OpTrace.completion_needs_start (pre : OpTrace) (r : AsyncResult) (post : OpTrace)
    (h : OpTrace.behaviorClass (pre ++ OpEvent.complete r :: post) = BehaviorClass.defined) :
    OpTrace.runFrom .created pre = .ok .started ∧ ∃ res, OpEvent.start res ∈ pre := by
  simp only [OpTrace.behaviorClass] at h
  split at h
  rename_i st heq
  have hb : (OpTrace.runFrom .created pre >>= fun st' => OpTrace.runFrom st' (OpEvent.complete r :: post)) =
      Except.ok st := by
    rw [← OpTrace.runFrom_append, ← OpTrace.run_eq_runFrom]
    exact heq
  cases hpre : OpTrace.runFrom .created pre with
  | error v =>
      rw [hpre, OpTrace.runFrom_error] at hb
      cases hb
  | ok st' =>
      rw [hpre] at hb
      cases hstep : OpStatus.step st' (OpEvent.complete r) with
      | error v =>
          simp only [Except.bind_ok, OpTrace.runFrom_cons, hstep, OpTrace.runFrom_error] at hb
          cases hb
      | ok st'' =>
          simp only [Except.bind_ok, OpTrace.runFrom_cons, hstep] at hb
          have hst : st' = .started := by
            cases st' <;> simp [OpStatus.step] at hstep ⊢
          subst hst
          exact ⟨rfl, (OpTrace.started_implies_start_event pre _ hpre).resolve_left (by simp)⟩
  · exact absurd h (by simp)

/-! ## Completion functions ([exec.async.ops]/6) -/

/-- [exec.async.ops]/6: a completion function accepts the operation's receiver as first
argument and the result datums as additional arguments; it invokes the receiver's
handler of its disposition. Ill-formed when `rcvr` is an lvalue or of const type. -/
def completionFunction (t : CompletionTag) (rcvr : Receiver) (category : ValueCategory) (const : Bool)
    (args : List Value) : Res Unit :=
  if const || category == .lvalue then Res.illFormed
  else
    match t with
    | .setValue => rcvr.valueHandler args
    | .setError => match args with
      | [e] => rcvr.errorHandler e
      | _ => Res.illFormed
    | .setStopped => match args with
      | [] => rcvr.stoppedHandler
      | _ => Res.illFormed

/-- A valid invocation of a completion function: a completion operation. -/
def CompletionOperation (t : CompletionTag) (rcvr : Receiver) (args : List Value) : Prop :=
  ∃ r : AsyncResult, r.disposition = t.disposition ∧ r.datums = args ∧ r.wellFormed = true ∧
    (completionFunction t rcvr .xvalue false args).wellFormed = true

/-- [exec.async.ops]/6: the completion tag is the unqualified type of the completion function. -/
def completionTagType : CompletionTag → Ty
  | .setValue => .entity 1
  | .setError => .entity 2
  | .setStopped => .entity 3

/-! ## Senders ([exec.async.ops]/9) -/

/-- A sender ([exec.async.ops]/9): a factory for asynchronous operations, with associated
attributes (`get_env(sndr)`) and completion signatures determined by the sender type and the
environment type. -/
structure Sender where
  /-- the sender's attributes -/
  attrs : Env := Env.empty
  /-- completion signatures given the environment of the receiver -/
  sigs : Env → Res CompletionSignatures := fun _ => Res.illFormed
  /-- `connect(sndr, rcvr)`: creates an asynchronous operation whose receiver is `rcvr` -/
  connect : Receiver → OperationState := fun rcvr => { rcvr := rcvr }
  /-- the sender's parent sender, if it is a child sender -/
  parent : Option Nat := none
  deriving Inhabited

/-- [exec.async.ops]/9: connecting a sender to a receiver creates an operation whose receiver and
environment are equal to those of the receiver used to create it; a sender satisfies this
requirement when its `connect` keeps the receiver. -/
def Sender.connectsCorrectly (s : Sender) : Prop :=
  ∀ rcvr, (s.connect rcvr).rcvr.env = rcvr.env

/-- A sender whose `connect` stores the receiver connects correctly. -/
theorem Sender.connectsCorrectly_default : Sender.connectsCorrectly default := by
  intro rcvr; rfl

/-- A sender is valid or invalid; it becomes invalid when its parent becomes invalid. -/
def Sender.valid (isParentValid : Nat → Bool) (s : Sender) : Bool :=
  match s.parent with
  | none => true
  | some p => isParentValid p

/-- [exec.async.ops]/12: a sender type and an environment type determine the completion
signatures of the operation created by connecting it to a receiver with that environment; the
receiver's type plays no role. -/
theorem Sender.sigs_congr (s : Sender) (r₁ r₂ : Receiver) (h : r₁.env = r₂.env) :
    s.sigs r₁.env = s.sigs r₂.env := by rw [h]

/-- A non-dependent sender ([exec.async.ops]/12): its completion signatures do not depend on the
execution environment. -/
def Sender.NonDependent (s : Sender) : Prop := ∃ cs, ∀ env, s.sigs env = Res.pure cs

theorem Sender.nonDependent_sigs (s : Sender) (h : s.NonDependent) (env env' : Env) :
    s.sigs env = s.sigs env' := by
  obtain ⟨cs, hcs⟩ := h; rw [hcs env, hcs env']

/-! ## Schedulers ([exec.async.ops]/10) -/

/-- A scheduler type ([exec.sched]/1): `schedule` is a customization point object accepting a
scheduler; a scheduler is a factory for senders. -/
structure SchedulerType where
  /-- `schedule(sch)`: a schedule-expression -/
  schedule : Scheduler → Sender
  /-- `sch1 == sch2` -/
  beq : Scheduler → Scheduler → Bool := fun a b => a == b
  deriving Inhabited

/-- A schedule sender: the result of a schedule expression. -/
abbrev ScheduleSender := Sender

/-- The execution resource a schedule sender's operations complete on. -/
def Scheduler.resourceOf (s : Scheduler) : Resource := s.resource

/-- [exec.async.ops]/10: on success, an operation produced by a schedule sender completes with a value
completion carrying no result datums. -/
def Scheduler.scheduleSuccess (_st : SchedulerType) (_sch : Scheduler) : AsyncResult :=
  AsyncResult.valueUnit

/-! ## Completion schedulers ([exec.async.ops]/11) -/

/-- [exec.async.ops]/11: an asynchronous operation has one or more associated completion
schedulers for each of its possible dispositions. -/
def CompletionSchedulers := Disposition → List Scheduler

/-- A completion scheduler of disposition `d` is a scheduler on which the operation's `d`
completion operation can execute. -/
def CompletionSchedulers.of (cs : CompletionSchedulers) (d : Disposition) : List Scheduler := cs d

/-- A value completion scheduler. -/
def CompletionSchedulers.value (cs : CompletionSchedulers) : List Scheduler := cs .value

/-- An error completion scheduler. -/
def CompletionSchedulers.error (cs : CompletionSchedulers) : List Scheduler := cs .error

/-- A stopped completion scheduler. -/
def CompletionSchedulers.stopped (cs : CompletionSchedulers) : List Scheduler := cs .stopped

/-- Multiple schedulers can refer to the same execution resource ([exec.async.ops]/10). -/
theorem Scheduler.many_same_resource (r : Resource) (i j : Nat) (h : i ≠ j) :
    (⟨r, i, d, g⟩ : Scheduler) ≠ ⟨r, j, d, g⟩ ∧ (⟨r, i, d, g⟩ : Scheduler).resource = (⟨r, j, d, g⟩ : Scheduler).resource := by
  refine ⟨fun e => h (congrArg Scheduler.index e), rfl⟩

/-! ## Attributes ([exec.async.ops]/12) -/

/-- The query object for reading the completion scheduler of disposition `t` from a sender's
attributes. -/
def completionSchedulerQuery (t : CompletionTag) : QueryTag := .getCompletionScheduler t

/-- [exec.async.ops]/12: if a completion scheduler query for tag `t` is well-formed, the returned
completion scheduler is the operation's completion scheduler of that disposition, for every
asynchronous operation the sender creates; so it is unique for that disposition. -/
def Sender.completionSchedulerUnique (s : Sender) (t : CompletionTag) : Prop :=
  ∀ sch, (Env.asConst s.attrs).query (completionSchedulerQuery t) [] = Res.pure (Value.scheduler sch) →
    ∀ rcvr, (s.connect rcvr).completionSchedulers t.disposition = [sch]

/-- [exec.async.ops]/12: a sender whose attributes report no completion scheduler vacuously
satisfies uniqueness. -/
theorem Sender.completionSchedulerUnique_of_illFormed (s : Sender) (t : CompletionTag)
    (h : (Env.asConst s.attrs).query (completionSchedulerQuery t) [] = Res.illFormed) :
    s.completionSchedulerUnique t := by
  intro sch hq
  rw [h] at hq
  cases hq

/-- [exec.async.ops]/12: a schedule sender is required to have a value completion scheduler attribute
whose value is equal to the scheduler that produced it. -/
def ScheduleSender.hasValueCompletionScheduler (sch : Scheduler) (s : ScheduleSender) : Prop :=
  (Env.asConst s.attrs).query (completionSchedulerQuery .setValue) [] = Res.pure (Value.scheduler sch)

/-! ## Completion signatures ([exec.async.ops]/13) -/

/-- A completion signature `Tag(Args...)` as a function type whose return type is the tag. -/
def CompletionSig.toFn (sig : CompletionSig) : Ty :=
  .fn (completionTagType sig.tag) (TyList.ofList sig.args)

/-- The completion operation `set(rcvr, args...)` has function type
`decltype(auto(set))(decltype((args))...)`, which is `Tag(Args...)`. -/
def completionOperationType (t : CompletionTag) (argTypes : List Ty) : Ty :=
  .fn (completionTagType t) (TyList.ofList argTypes)

/-- [exec.async.ops]/13: `Sig` is associated with the completion operation `set(rcvr, args...)`
iff `MATCHING-SIG(Sig, F)` is `true`. -/
def CompletionSig.associated (sig : CompletionSig) (t : CompletionTag) (argTypes : List Ty) : Bool :=
  matchingSig sig.toFn (completionOperationType t argTypes)

/-- Injectivity of the tag-type mapping used in `associated_iff`. -/
theorem completionTagType.inj {a b : CompletionTag} (h : completionTagType a = completionTagType b) : a = b := by
  cases a <;> cases b <;> simp_all [completionTagType]

/-- A signature is associated with a completion operation exactly when it has the same tag and
argument types. -/
theorem CompletionSig.associated_iff (sig : CompletionSig) (t : CompletionTag) (argTypes : List Ty) :
    sig.associated t argTypes = true ↔ sig.tag = t ∧ sig.args = argTypes := by
  simp only [associated, toFn, completionOperationType, matchingSig, Bool.and_eq_true,
    beq_eq_of_decide]
  constructor
  · intro ⟨h1, h2⟩
    have h3 := congrArg TyList.toList h2
    simp only [TyList.toList_ofList] at h3
    exact ⟨completionTagType.inj h1, h3⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- [exec.async.ops]/13: a sender type and an environment type determine the completion signatures
of the operation created by connecting the sender with a receiver having that environment. -/
def Sender.signaturesFor (s : Sender) (env : Env) : Res CompletionSignatures := s.sigs env

/-- Every associated signature has the same arity as the argument list of the completion
operation it describes. -/
theorem CompletionSig.associated_length (sig : CompletionSig) (t : CompletionTag) (args : List Ty)
    (h : sig.associated t args = true) : sig.args.length = args.length := by
  have := (associated_iff sig t args).1 h
  rw [this.2]

/-! ## Sender algorithms ([exec.async.ops]/14) -/

/-- [exec.async.ops]/14: the three categories of sender algorithms. -/
inductive SenderAlgorithmKind where
  /-- takes non-senders as arguments and returns a sender -/
  | factory
  /-- constructs and returns a parent sender from child senders and extra arguments -/
  | adaptor
  /-- takes one or more senders and extra arguments; its return type is not a sender -/
  | consumer
  deriving Repr, DecidableEq, Inhabited

/-- The inputs and output of a sender algorithm. -/
structure SenderAlgorithm where
  /-- the category -/
  kind : SenderAlgorithmKind
  /-- whether each argument is a sender -/
  argsAreSenders : List Bool
  /-- whether the return type is the type of a sender -/
  returnsSender : Bool
  /-- the number of child senders, for an adaptor -/
  children : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [exec.async.ops]/14: a factory takes non-senders and returns a sender. -/
def SenderAlgorithm.isFactory (a : SenderAlgorithm) : Bool :=
  a.argsAreSenders.all (· = false) && a.returnsSender

/-- [exec.async.ops]/14: an adaptor returns a parent sender constructed from one or more child
senders and a possibly empty set of additional arguments. -/
def SenderAlgorithm.isAdaptor (a : SenderAlgorithm) : Bool :=
  (1 ≤ a.children) && a.returnsSender && (a.children ≤ a.argsAreSenders.length)

/-- [exec.async.ops]/14: a consumer takes one or more senders and returns a non-sender. -/
def SenderAlgorithm.isConsumer (a : SenderAlgorithm) : Bool :=
  a.argsAreSenders.any (· = true) && !a.returnsSender

/-- A factory never takes a sender; a consumer never returns one. -/
theorem SenderAlgorithm.factory_not_consumer (a : SenderAlgorithm) : (a.isFactory && a.isConsumer) = false := by
  cases h : a.returnsSender <;> simp [isFactory, isConsumer, h]

/-- `just(x)`: a sender factory. -/
theorem SenderAlgorithm.just_isFactory :
    (⟨.factory, [false], true, 0⟩ : SenderAlgorithm).isFactory = true := by decide

/-- `then(sndr, fn)`: a sender adaptor with one child sender and one extra argument. -/
theorem SenderAlgorithm.then_isAdaptor :
    (⟨.adaptor, [true, false], true, 1⟩ : SenderAlgorithm).isAdaptor = true := by decide

/-- `sync_wait(sndr)`: a sender consumer. -/
theorem SenderAlgorithm.sync_wait_isConsumer :
    (⟨.consumer, [true], false, 0⟩ : SenderAlgorithm).isConsumer = true := by decide

/-- The sender algorithms named in [exec.general]/3 as examples: factories, adaptors and consumers. -/
def senderAlgorithmExamples : List SenderAlgorithm :=
  [⟨.factory, [false, false], true, 0⟩, ⟨.adaptor, [true, true], true, 2⟩, ⟨.consumer, [true], false, 0⟩]

theorem senderAlgorithmExamples_spec :
    senderAlgorithmExamples.map (·.kind) = [.factory, .adaptor, .consumer] := by decide

/-- Parent and child operations: a child operation is created by the parent operation. -/
structure OperationRef where
  /-- identity of the operation -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [exec.async.ops]/2: a child operation, if started, completes before the parent operation
completes. `completionTime` gives the time at which an operation's completion operation begins,
`none` if it never completes. -/
def ChildCompletesBeforeParent (completionTime : OperationRef → Option Nat) (child parent : OperationRef) : Prop :=
  ∀ tc, completionTime child = some tc → ∃ tp, completionTime parent = some tp ∧ tc < tp

/-- [exec.async.ops]/2 (note): an operation executes synchronously when it completes during
the execution of its start operation on the thread that started it; the trace then consists
of the start immediately followed by the completion. -/
def Synchronous (t : OpTrace) : Prop := ∃ r res, t = [OpEvent.start res, OpEvent.complete r]

/-- [exec.async.ops]/2: an asynchronous operation's completion is deferred when events
other than its own start and completion occur in between. -/
inductive Asynchronous : OpTrace → Prop where
  /-- synchronous completion -/
  | synchronous (r : AsyncResult) (res : Resource) : Asynchronous [OpEvent.start res, OpEvent.complete r]
  /-- deferred completion: a non-empty sequence of intervening events -/
  | deferred (r : AsyncResult) (res : Resource) (pre : List OpEvent) (hne : pre ≠ []) :
      Asynchronous ([OpEvent.start res] ++ pre ++ [OpEvent.complete r])

/-- An asynchronous operation can execute synchronously: a synchronous trace is a trace of an
asynchronous operation. -/
theorem Asynchronous_of_synchronous {t : OpTrace} (h : Synchronous t) : Asynchronous t := by
  obtain ⟨r, res, rfl⟩ := h
  exact .synchronous r res

/-- The parent operation of a child ([exec.async.ops]/2). -/
def ParentOperation (createdBy : OperationRef → Option OperationRef) (child : OperationRef) : Option OperationRef :=
  createdBy child

end CppStd.Exec.Part01
