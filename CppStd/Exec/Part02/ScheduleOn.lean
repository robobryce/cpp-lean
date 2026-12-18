import CppStd.Exec.Part02.Adapt

/-!
# Scheduling adaptors

[exec.schedule.from] `schedule_from`, [exec.starts.on] `starts_on`,
[exec.continues.on] `continues_on` and [exec.on] `on`.
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## Trace predicates for scheduling behaviour -/

/-- The agents on which a child asynchronous operation was started in a
trace. -/
def startAgents (child : Nat) (t : Trace) : List Agent :=
  t.filterMap (fun e => match e with
    | .startOn c a => if c == child then some a else none
    | _ => none)

@[simp] theorem startAgents_nil (child : Nat) : startAgents child [] = [] := rfl

theorem startAgents_mem {child : Nat} {t : Trace} {a : Agent} :
    a ∈ startAgents child t ↔ Event.startOn child a ∈ t := by
  simp only [startAgents, List.mem_filterMap]
  constructor
  · intro h
    obtain ⟨e, he, hval⟩ := h
    cases e with
    | startOn c a' =>
      by_cases hc : c = child
      · subst hc
        simp only [beq_self_eq_true, reduceIte, Option.some.injEq] at hval
        rw [← hval]; exact he
      · simp [hc] at hval
    | _ => simp only at hval; exact absurd hval (by simp)
  · intro he; exact ⟨Event.startOn child a, he, by simp⟩

/-- Execution was transferred to an agent of the scheduler's resource
before position `i` of the trace. -/
def transferredBefore (sch : Scheduler) (t : Trace) (i : Nat) : Prop :=
  ∃ j, j < i ∧ t[j]? = some (.transfer (.of sch.id))

/-- The trace ends with an error completion executed on an unspecified
agent: the failure mode of every scheduling operation in this subclause. -/
def CompletedWithErrorOnUnspecified (t : Trace) : Prop :=
  ∃ args, t[t.length - 1]? = some (.completion .setError args) ∧ .transfer .unspecified ∈ t

/-- The trace's completions are all executed on an agent of `sch`'s
resource. -/
def CompletionsOnResource (sch : Scheduler) (t : Trace) : Prop :=
  ∀ i, ∀ tag args, t[i]? = some (.completion tag args) → transferredBefore sch t i

/-! ## [exec.schedule.from] `execution::schedule_from` -/

def scheduleFromTag : Ty := tagTy ids.scheduleFrom

/-- [exec.schedule.from]/1: `schedule_from(sndr)` is ill-formed if
`decltype((sndr))` does not satisfy `sender`. -/
def scheduleFromWellFormed (ti : TypeInfo) (sndr : Ty) : Bool := sender ti sndr

/-- [exec.schedule.from]/1: otherwise it is expression-equivalent to
`make-sender(schedule_from, {}, sndr)`. -/
def scheduleFromExpr (sndr : Ty) : Ty := makeSenderTy scheduleFromTag (.tuple .nil) [sndr]

/-- `schedule_from` has exactly the one child sender and an empty data
object (`{}`). -/
theorem scheduleFromExpr_shape (sndr : Ty) :
    scheduleFromExpr sndr = .productType scheduleFromTag (.tuple .nil) (.ofList [sndr]) := rfl

/-! ## [exec.starts.on] `execution::starts_on` -/

def startsOnTag : Ty := tagTy ids.startsOn
def continuesOnTag : Ty := tagTy ids.continuesOn
def onTag : Ty := tagTy ids.on

/-- The entity id of the lambda `[]() mutable noexcept(...) { return
std::move(sndr); }` of [exec.starts.on]/4. -/
def startsOnLambdaId : EntityId := ids.lambda

/-- [exec.starts.on]/2: `starts_on(sch, sndr)` is ill-formed unless
`decltype((sch))` satisfies `scheduler` and `decltype((sndr))` satisfies
`sender`. -/
def startsOnWellFormed (ti : TypeInfo) (sch sndr : Ty) : Bool :=
  ti.isScheduler sch && sender ti sndr

/-- [exec.starts.on]/3: otherwise it is expression-equivalent to
`make-sender(starts_on, sch, sndr)`. -/
def startsOnExpr (sch sndr : Ty) : Ty := makeSenderTy startsOnTag sch [sndr]

/-- [exec.continues.on]/3: `continues_on(sndr, sch)` is expression-equivalent
to `make-sender(continues_on, sch, schedule_from(sndr))`. -/
def continuesOnExpr (sch sndr : Ty) : Ty := makeSenderTy continuesOnTag sch [sndr]

/-- The type of the `just()` sender. -/
def justUnitExpr : Ty := makeSenderTy (tagTy ids.just) (.tuple .nil) []

/-- [exec.starts.on]/4: `starts_on.transform_sender(set_value, out_sndr,
env)` is equivalent to `let_value(continues_on(just(), sch), [sndr = ...]()
mutable noexcept(is_nothrow_move_constructible_v<decay_t<OutSndr>>) {
return std::move(sndr); })`. -/
def startsOnTransform (sch sndr : Ty) : Ty :=
  let fn := .tpl startsOnLambdaId (.ofList [sndr])
  makeSenderTy (tagTy ids.letValue) fn [continuesOnExpr sch (scheduleFromExpr justUnitExpr)]

theorem startsOnTransform_shape (sch sndr : Ty) :
    startsOnTransform sch sndr =
      makeSenderTy (tagTy ids.letValue) (.tpl startsOnLambdaId (.ofList [sndr]))
        [makeSenderTy continuesOnTag sch [makeSenderTy scheduleFromTag (.tuple .nil) [justUnitExpr]]] := rfl

/-- [exec.starts.on]/4: if `sender-for<OutSndr, starts_on_t>` is `false`, the
`transform_sender` expression is ill-formed. -/
def startsOnTransformRequirement (ti : TypeInfo) (OutSndr : Ty) : Requirement :=
  ⟨senderFor ti OutSndr startsOnTag, .illFormed⟩

/-- [exec.starts.on]/5: calling `start(op)` shall start `sndr` on an
execution agent of `sch`'s associated execution resource; if scheduling
fails, an error completion on `out_rcvr` is executed on an unspecified
agent. -/
def StartsWithScheduling (op : List Trace) (sch : Scheduler) (child : Nat) : Prop :=
  ∀ t ∈ op, Event.startOn child (.of sch.id) ∈ t ∨ CompletedWithErrorOnUnspecified t

theorem startsWithScheduling_of_startAgents (op : List Trace) (sch : Scheduler) (child : Nat)
    (h : ∀ t ∈ op, (.of sch.id) ∈ startAgents child t ∨ CompletedWithErrorOnUnspecified t) :
    StartsWithScheduling op sch child := by
  intro t ht
  have hv := h t ht
  rw [startAgents_mem] at hv
  exact hv

/-! ## [exec.continues.on] `execution::continues_on` -/

/-- [exec.continues.on]/2: `continues_on(sndr, sch)` is ill-formed unless
`Sch` satisfies `scheduler` and `Sndr` satisfies `sender`. -/
def continuesOnWellFormed (ti : TypeInfo) (sch sndr : Ty) : Bool :=
  ti.isScheduler sch && sender ti sndr

/-- `decayed-copyable-result-datums(cs)` ([exec.snd.expos]): every result
datum of every completion signature is decay-copyable. -/
def decayCopyableResultDatums (ti : TypeInfo) (cs : List Sig) : Bool :=
  cs.all (fun s => s.2.all (fun t => ti.constructibleFrom t.decay [t]))

/-- [exec.continues.on]/6 `check-types<Sndr, Env...>`: the signatures of
`schedule_result_t<data-type<Sndr>>` and of `child-type<Sndr>` are
computed in the forwarded environment, and the child's result datums must
be decay-copyable; otherwise `unspecified-exception` is thrown. -/
def continuesOnCheckTypes (ti : TypeInfo) (fuel : Nat) (Sndr : Ty) (envs : List Ty) : CheckResult :=
  match ti.scheduleResult ((ti.dataType Sndr).getD .void) with
  | none => .throwsUnspecified
  | some r =>
    match getCompletionSignatures ti fuel r envs, ti.childType Sndr 0 with
    | some (.sigs _), some c =>
      match getCompletionSignatures ti fuel c envs with
      | some (.sigs cs) => if decayCopyableResultDatums ti cs then .ok else .throwsUnspecified
      | _ => .throwsUnspecified
    | _, _ => .throwsUnspecified

theorem continuesOnCheckTypes_ok (ti : TypeInfo) (fuel : Nat) (Sndr r c : Ty) (envs : List Ty)
    (hr : ti.scheduleResult ((ti.dataType Sndr).getD .void) = some r)
    (hc : ti.childType Sndr 0 = some c)
    (h1 : getCompletionSignatures ti fuel r envs = some (.sigs []))
    (h2 : getCompletionSignatures ti fuel c envs = some (.sigs [])) :
    continuesOnCheckTypes ti fuel Sndr envs = .ok := by
  simp [continuesOnCheckTypes, hr, hc, h1, h2, decayCopyableResultDatums]

/-- [exec.continues.on]/7: `as-tuple<Tag(Args...)>` denotes
`decayed-tuple<Tag, Args...>`. -/
def asTupleTagged (s : Sig) : Ty := decayedTuple ((.completionTag s.1) :: s.2)

/-- [exec.continues.on]/7: `is-nothrow-decay-copy-sig<Tag(Args...)>` is
`(is_nothrow_constructible_v<decay_t<Args>, Args> && ...)`. -/
def isNothrowDecayCopySig (ntc : Ty → List Ty → Bool) (s : Sig) : Bool :=
  s.2.all (fun t => ntc t.decay [t])

/-- [exec.continues.on]/7: the `error-completion` pack is
`set_error_t(exception_ptr)` if some signature is not nothrow-decay-copy,
and empty otherwise. -/
def errorCompletionPack (ntc : Ty → List Ty → Bool) (Sigs : List Sig) : List Ty :=
  if Sigs.all (isNothrowDecayCopySig ntc) then [] else [.fn (.completionTag .setError) (.ofList [.exceptionPtr])]

theorem errorCompletionPack_allNothrow {ntc : Ty → List Ty → Bool} {Sigs : List Sig}
    (h : Sigs.all (isNothrowDecayCopySig ntc)) : errorCompletionPack ntc Sigs = [] := by
  simp [errorCompletionPack, h]

theorem errorCompletionPack_someThrowing {ntc : Ty → List Ty → Bool} {Sigs : List Sig}
    (h : ¬ Sigs.all (isNothrowDecayCopySig ntc)) :
    errorCompletionPack ntc Sigs = [.fn (.completionTag .setError) (.ofList [.exceptionPtr])] := by
  simp [errorCompletionPack, h]

/-- [exec.continues.on]/7: `variant_t` is
`variant<monostate, as-tuple<Sigs>..., error-completion...>` with duplicate
types removed, where `Sigs` are the child's completion signatures in the
receiver's environment. `ntc T Args` is `is_nothrow_constructible_v<T, Args>`. -/
def continuesOnSigs (ti : TypeInfo) (fuel : Nat) (Sndr rcvrEnvTy : Ty) : List Sig :=
  (completionSignaturesOf ti fuel (ti.childType Sndr 0 |>.getD .void) [rcvrEnvTy]).getD []

/-- The alternatives of `variant_t` before duplicate removal. -/
def continuesOnAlternativesRaw (ntc : Ty → List Ty → Bool) (Sigs : List Sig) : List Ty :=
  (.monostate :: Sigs.map asTupleTagged) ++ errorCompletionPack ntc Sigs

/-- The alternatives of `variant_t`: duplicates removed. -/
def continuesOnAlternatives (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool)
    (Sndr rcvrEnvTy : Ty) : List Ty :=
  (continuesOnAlternativesRaw ntc (continuesOnSigs ti fuel Sndr rcvrEnvTy)).eraseDups

def continuesOnVariant (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool)
    (Sndr rcvrEnvTy : Ty) : Ty := .variant (.ofList (continuesOnAlternatives ti fuel ntc Sndr rcvrEnvTy))

theorem continuesOnAlternatives_noDups (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool)
    (Sndr rcvrEnvTy : Ty) :
    continuesOnAlternatives ti fuel ntc Sndr rcvrEnvTy =
      (continuesOnAlternativesRaw ntc (continuesOnSigs ti fuel Sndr rcvrEnvTy)).eraseDups := rfl

/-- `monostate` is always an alternative of `variant_t`. -/
theorem continuesOnVariant_mem_monostate (ti : TypeInfo) (fuel : Nat) (ntc : Ty → List Ty → Bool)
    (Sndr rcvrEnvTy : Ty) :
    Ty.monostate ∈ continuesOnAlternatives ti fuel ntc Sndr rcvrEnvTy := by
  rw [continuesOnAlternatives_noDups, List.mem_eraseDups, continuesOnAlternativesRaw]
  simp

/-- The async result stored by `state-type`: `monostate`, a tagged tuple of
result datums, or an `exception_ptr`. -/
inductive ContinuesOnResult where
  | monostate
  | result (tag : CompletionTag) (args : List Val)
  | error (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- [exec.continues.on]/6: `state-type` holds the receiver, the async
result and the operation state of the scheduled continuation. -/
structure ContinuesOnState where
  /-- `async-result`, an object of `variant_t`. -/
  asyncResult : ContinuesOnResult
  /-- Whether the scheduled `op-state` has been started. -/
  opStarted : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [exec.continues.on]/8: `receiver_t::set_value() &&` visits the async
result; unless it is `monostate`, the stored tag is invoked on the outer
receiver with the stored datums. -/
def continuesOnReceiverSetValue (r : ContinuesOnResult) : Trace :=
  match r with
  | .monostate => []
  | .result tag args => [.completion tag args]
  | .error e => [.completion .setError [.exn e]]

theorem continuesOnReceiverSetValue_monostate : continuesOnReceiverSetValue .monostate = [] := rfl

theorem continuesOnReceiverSetValue_result (tag : CompletionTag) (args : List Val) :
    continuesOnReceiverSetValue (.result tag args) = [.completion tag args] := rfl

/-- [exec.continues.on]/8: `receiver_t::set_error(err) &&` and
`set_stopped() &&` forward to the outer receiver. -/
def continuesOnReceiverSetError (err : Val) : Trace := [.completion .setError [err]]

def continuesOnReceiverSetStopped : Trace := [.completion .setStopped []]

/-- [exec.continues.on]/8: `receiver_t::get_env()` is
`FWD-ENV(get_env(state->rcvr))`. -/
def continuesOnReceiverEnv (rcvrEnv : Env) : Env := fwdEnv rcvrEnv

/-- [exec.continues.on]/9: the `noexcept` clause of `get-state` is `true` iff
construction of the `state-type` object (i.e. `connect(schedule(sch),
receiver_t{nullptr})`) is not potentially throwing. -/
def continuesOnGetStateNothrow (connectNothrow : Bool) : Bool := connectNothrow

/-- [exec.continues.on]/10: `complete` emplaces `decayed-tuple<Tag, Args...>`
into `async-result`; on an exception, if the construction is potentially
throwing, it emplaces `tuple<set_error_t, exception_ptr>` instead; then it
starts `op-state`. -/
def continuesOnComplete (nothrow : Bool) (o : Outcome (CompletionTag × List Val))
    (st : ContinuesOnState) : ContinuesOnState × Trace :=
  match o with
  | .returned (tag, args) => ({ st with asyncResult := .result tag args, opStarted := true }, [])
  | .threw e =>
    ({ st with asyncResult := if nothrow then st.asyncResult else .error e, opStarted := true }, [])

theorem continuesOnComplete_returned (nothrow : Bool) (tag : CompletionTag) (args : List Val)
    (st : ContinuesOnState) :
    continuesOnComplete nothrow (.returned (tag, args)) st =
      ({ st with asyncResult := .result tag args, opStarted := true }, []) := rfl

/-- When the construction throws and may throw, the result becomes an
`exception_ptr` error, which the receiver then forwards as `set_error`. -/
theorem continuesOnComplete_threw_throwing {nothrow : Bool} (h : nothrow = false) (e : Exn)
    (st : ContinuesOnState) :
    (continuesOnComplete nothrow (.threw e) st).1.asyncResult = .error e := by
  simp [continuesOnComplete, h]

theorem continuesOnComplete_threw_nothrow {nothrow : Bool} (h : nothrow = true) (e : Exn)
    (st : ContinuesOnState) :
    (continuesOnComplete nothrow (.threw e) st).1.asyncResult = st.asyncResult := by
  simp [continuesOnComplete, h]

theorem continuesOnComplete_starts {nothrow : Bool} {o : Outcome (CompletionTag × List Val)}
    {st : ContinuesOnState} : (continuesOnComplete nothrow o st).1.opStarted = true := by
  cases o <;> simp only [continuesOnComplete]

/-- [exec.continues.on]/11: calling `start(op)` shall start `sndr` on the
current execution agent and execute completion operations on `out_rcvr`
on an agent of `sch`'s resource; on scheduling failure, an error completion
on an unspecified agent. -/
def ContinuesOnBehaviour (op : List Trace) (sch : Scheduler) (child : Nat) : Prop :=
  ∀ t ∈ op,
    (Event.startOn child .current ∈ t ∧ CompletionsOnResource sch t) ∨
      CompletedWithErrorOnUnspecified t

/-- Every completion of a trace satisfying the behaviour either follows a
transfer to `sch`'s resource or is the error completion of a failed
scheduling. -/
theorem continuesOnBehaviour_completions {op : List Trace} {sch : Scheduler} {child : Nat}
    (h : ContinuesOnBehaviour op sch child) {t : Trace} (ht : t ∈ op) {i : Nat} {tag : CompletionTag}
    {args : List Val} (hc : t[i]? = some (.completion tag args))
    (hnot : ¬ CompletedWithErrorOnUnspecified t) : transferredBefore sch t i :=
  (h t ht).resolve_right hnot |>.2 i tag args hc

/-! ## [exec.on] `execution::on` -/

/-- [exec.on]/1: the two forms of the `on` adaptor. -/
inductive OnForm where
  /-- `on(sch, sndr)`. -/
  | startOn
  /-- `on(sndr, sch, closure)`. -/
  | completeOn
  deriving Repr, DecidableEq, Inhabited

/-- [exec.on]/2: `on(sch, sndr)` is ill-formed if `sch` is not a scheduler,
or if `sndr` is neither a sender nor a pipeable closure, or is both. -/
def onWellFormed2 (ti : TypeInfo) (sch sndr : Ty) (sndrIsClosure : Bool) : Bool :=
  ti.isScheduler sch && ((sender ti sndr && !sndrIsClosure) || (!sender ti sndr && sndrIsClosure))

theorem onWellFormed2_sender (ti : TypeInfo) (sch sndr : Ty) (hs : ti.isScheduler sch)
    (hsend : sender ti sndr) (hc : sndrIsClosure = false) : onWellFormed2 ti sch sndr sndrIsClosure = true := by
  simp [onWellFormed2, hs, hsend, hc]

theorem onWellFormed2_both (ti : TypeInfo) (sch sndr : Ty) (sndrIsClosure : Bool)
    (hsend : sender ti sndr) (hc : sndrIsClosure = true) : onWellFormed2 ti sch sndr sndrIsClosure = false := by
  simp [onWellFormed2, hsend, hc]

/-- [exec.on]/3: when `sndr` is a sender, `on(sch, sndr)` is
expression-equivalent to `make-sender(on, sch, sndr)`. -/
def onExpr2 (sch sndr : Ty) : Ty := makeSenderTy onTag sch [sndr]

/-- [exec.on]/4: `on(sndr, sch, closure)` is ill-formed unless `sch` is a
scheduler, `sndr` a sender and `closure` a pipeable closure. -/
def onWellFormed3 (ti : TypeInfo) (sch sndr : Ty) (closureIsPipeable : Bool) : Bool :=
  ti.isScheduler sch && sender ti sndr && closureIsPipeable

/-- [exec.on]/4: otherwise it is expression-equivalent to
`make-sender(on, product-type{sch, closure}, sndr)`. -/
def onExpr3 (sch closure sndr : Ty) : Ty := makeSenderTy onTag (productTypeTy [sch, closure]) [sndr]

/-- [exec.on]/5: `on.transform_sender(set_value, out_sndr, env)` is
ill-formed if `sender-for<OutSndr, on_t>` is `false`. -/
def onTransformRequirement (ti : TypeInfo) (OutSndr : Ty) : Requirement :=
  ⟨senderFor ti OutSndr onTag, .illFormed⟩

/-- [exec.snd.expos] `call-with-default(q, d, env)`: `env.query(q)` when
valid, otherwise `d`. -/
def callWithDefault (q : Query) (d : QueryVal) (env : Env) : QueryVal :=
  (env.query q).getD d

theorem callWithDefault_query {q : Query} {v : QueryVal} {d : QueryVal} {env : Env}
    (h : env.query q = some v) : callWithDefault q d env = v := by simp [callWithDefault, h]

theorem callWithDefault_default {q : Query} {d : QueryVal} {env : Env}
    (h : env.query q = none) : callWithDefault q d env = d := by simp [callWithDefault, h]

/-- [exec.on]/6: `call-with-default(q, d, env1, env2)` asks `env1` and falls
back to `env2` and then to the default. -/
def callWithDefault2 (q : Query) (d : QueryVal) (env1 env2 : Env) : QueryVal :=
  (env1.query q).getD (callWithDefault q d env2)

theorem callWithDefault2_first {q : Query} {v d : QueryVal} {env1 env2 : Env}
    (h : env1.query q = some v) : callWithDefault2 q d env1 env2 = v := by
  simp [callWithDefault2, h]

theorem callWithDefault2_second {q : Query} {v d : QueryVal} {env1 env2 : Env}
    (h1 : env1.query q = none) (h2 : env2.query q = some v) : callWithDefault2 q d env1 env2 = v := by
  simp [callWithDefault2, h1, callWithDefault_query h2]

/-- `not-a-scheduler()` ([exec.snd.expos]). -/
def notAScheduler : Scheduler := ⟨.void, .void, 0⟩

/-- The scheduler named by a query result, if it names one. -/
def schedulerOfQueryVal (v : QueryVal) : Scheduler :=
  match v with
  | .scheduler s => s
  | _ => notAScheduler

/-- The data object of `on(sndr, sch, closure)`: either a scheduler or a
pair of a scheduler and a closure. -/
inductive OnData where
  /-- `decltype(data)` satisfies `scheduler`. -/
  | scheduler (sch : Ty)
  /-- `[sch, closure] = data`. -/
  | closure (sch : Ty) (closure : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- [exec.on]/6: `on.transform_sender(set_value, out_sndr, env)` has effects
equivalent to the code block: with a scheduler `sch` as data,
`continues_on(starts_on(sch, child), orig_sch)` where `orig_sch` is
`call-with-default(get_start_scheduler, not-a-scheduler, env)`; with
`[sch, closure]`, `continues_on(closure(continues_on(child, sch)), orig_sch)`
where `orig_sch` is `call-with-default(get_completion_scheduler<set_value_t>,
not-a-scheduler, get_env(child), env)`. -/
def onTransform (data : OnData) (child origSchTy : Ty)
    (closureApply : Ty → Option Ty) : Option Ty :=
  match data with
  | .scheduler sch => some (continuesOnExpr origSchTy (startsOnExpr sch child))
  | .closure sch _c =>
    ((closureApply (continuesOnExpr sch child)).map (continuesOnExpr origSchTy))

theorem onTransform_scheduler (sch child origSchTy : Ty)
    (closureApply : Ty → Option Ty) :
    onTransform (.scheduler sch) child origSchTy closureApply =
      some (continuesOnExpr origSchTy (startsOnExpr sch child)) := rfl

theorem onTransform_closure (sch _c child origSchTy : Ty)
    (closureApply : Ty → Option Ty) (inner : Ty) (h : closureApply (continuesOnExpr sch child) = some inner) :
    onTransform (.closure sch c) child origSchTy closureApply = some (continuesOnExpr origSchTy inner) := by
  simp only [onTransform, h, Option.map_some]

theorem onTransform_closure_illFormed (sch c child origSchTy : Ty)
    (closureApply : Ty → Option Ty) (h : closureApply (continuesOnExpr sch child) = none) :
    onTransform (.closure sch c) child origSchTy closureApply = none := by
  simp only [onTransform, h, Option.map_none]

/-- [exec.on]/7: calling `start(op)` for `on(sch, sndr)` shall remember the
current scheduler (`get_start_scheduler(get_env(rcvr))`), start `sndr` on
`sch`'s resource, transfer back to the remembered scheduler's resource on
completion, and forward `sndr`'s async result to `out_rcvr`; scheduling
failure yields an error completion on an unspecified agent. -/
def OnStartOnBehaviour (op : List Trace) (sch remembered : Scheduler) (child : Nat) : Prop :=
  ∀ t ∈ op,
    (Event.startOn child (.of sch.id) ∈ t ∧
      CompletionsOnResource remembered t) ∨
      CompletedWithErrorOnUnspecified t

/-- [exec.on]/8: calling `start(op)` for `on(sndr, sch, closure)` shall
remember `get_completion_scheduler<set_value_t>(get_env(sndr), get_env(out_rcvr))`,
start `sndr` on the current agent, transfer to `sch`'s resource on
completion, apply the closure there, transfer back to the remembered
scheduler's resource and forward the result; scheduling failure yields an
error completion on an unspecified agent. -/
def OnCompleteOnBehaviour (op : List Trace) (sch remembered : Scheduler) (child : Nat) : Prop :=
  ∀ t ∈ op,
    (Event.startOn child .current ∈ t ∧
      ∃ i j k, i < j ∧ j < k ∧ k < t.length ∧
        t[i]? = some (.transfer (.of sch.id)) ∧
        (∃ args, t[j]? = some (.invoke args)) ∧
        t[k]? = some (.transfer (.of remembered.id)) ∧
        CompletionsOnResource remembered t) ∨
      CompletedWithErrorOnUnspecified t

end CppStd.Exec.Part02
