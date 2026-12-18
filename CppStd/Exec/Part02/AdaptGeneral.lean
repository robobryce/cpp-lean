import CppStd.Exec.Part02.BulkWhenAll

/-!
# [exec.adapt.general] General

The set of sender adaptors the subclause specifies (/1), the completion
scheduler and completion domain queries of a parent sender as determined by
the semantics of the algorithm ([exec.snd.general]/3–4, referenced by /3),
and the recommended practice of /3 (communicating type errors through the
completion signatures).
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## The set of sender adaptors ([exec.adapt.general]/1) -/

/-- [exec.adapt.general]/1: the sender adaptors that [exec.adapt] specifies. -/
inductive Adaptor where
  /-- `write_env` ([exec.write.env]). -/
  | writeEnv
  /-- `unstoppable` ([exec.unstoppable]). -/
  | unstoppable
  /-- `starts_on` ([exec.starts.on]). -/
  | startsOn
  /-- `continues_on` ([exec.continues.on]). -/
  | continuesOn
  /-- `schedule_from` ([exec.schedule.from]). -/
  | scheduleFrom
  /-- `on` ([exec.on]). -/
  | on
  /-- `then` ([exec.then]). -/
  | then
  /-- `upon_error` ([exec.then]). -/
  | uponError
  /-- `upon_stopped` ([exec.then]). -/
  | uponStopped
  /-- `let_value` ([exec.let]). -/
  | letValue
  /-- `let_error` ([exec.let]). -/
  | letError
  /-- `let_stopped` ([exec.let]). -/
  | letStopped
  /-- `bulk` ([exec.bulk]). -/
  | bulk
  /-- `bulk_chunked` ([exec.bulk]). -/
  | bulkChunked
  /-- `bulk_unchunked` ([exec.bulk]). -/
  | bulkUnchunked
  /-- `when_all` ([exec.when.all]). -/
  | whenAll
  /-- `when_all_with_variant` ([exec.when.all]). -/
  | whenAllWithVariant
  deriving Repr, DecidableEq, Inhabited

/-- The tag type of the sender that an adaptor returns. -/
def Adaptor.tag : Adaptor → Ty
  | .writeEnv => writeEnvTag
  | .unstoppable => writeEnvTag
  | .startsOn => startsOnTag
  | .continuesOn => continuesOnTag
  | .scheduleFrom => scheduleFromTag
  | .on => onTag
  | .then => ThenCpo.tag .then
  | .uponError => ThenCpo.tag .uponError
  | .uponStopped => ThenCpo.tag .uponStopped
  | .letValue => LetCpo.tag .letValue
  | .letError => LetCpo.tag .letError
  | .letStopped => LetCpo.tag .letStopped
  | .bulk => BulkAlgo.tag .bulk
  | .bulkChunked => BulkAlgo.tag .bulkChunked
  | .bulkUnchunked => BulkAlgo.tag .bulkUnchunked
  | .whenAll => whenAllTag
  | .whenAllWithVariant => whenAllWithVariantTag

/-- Whether the name denotes a pipeable sender adaptor object
([exec.adapt.obj]/4) rather than a plain customization point object. -/
def Adaptor.pipeable : Adaptor → Bool
  | .writeEnv | .unstoppable | .startsOn | .continuesOn | .scheduleFrom | .whenAll
  | .whenAllWithVariant => false
  | .on | .then | .uponError | .uponStopped | .letValue | .letError | .letStopped
  | .bulk | .bulkChunked | .bulkUnchunked => true

/-- Every adaptor of the subclause takes at least one sender argument: the
minimum number of children of the sender it returns. -/
def Adaptor.minChildren : Adaptor → Nat := fun _ => 1

/-- [exec.adapt.general]/1: the type of the sender returned by the adaptor
for the given argument types (the sender argument last); `none` if the
argument list has the wrong shape. -/
def Adaptor.expr (policyCopyable : Bool) (a : Adaptor) : List Ty → Option Ty :=
  match a with
  | .writeEnv => fun args => match args with
    | [sndr, envTy] => some (writeEnvExpr sndr envTy)
    | _ => none
  | .unstoppable => fun args => match args with
    | [sndr] => some (unstoppableExpr sndr)
    | _ => none
  | .startsOn => fun args => match args with
    | [sch, sndr] => some (startsOnExpr sch sndr)
    | _ => none
  | .continuesOn => fun args => match args with
    | [sch, sndr] => some (continuesOnExpr sch sndr)
    | _ => none
  | .scheduleFrom => fun args => match args with
    | [sndr] => some (scheduleFromExpr sndr)
    | _ => none
  | .on => fun args => match args with
    | [sch, sndr] => some (onExpr2 sch sndr)
    | _ => none
  | .then => fun args => match args with
    | [f, sndr] => some (thenExpr .then f sndr)
    | _ => none
  | .uponError => fun args => match args with
    | [f, sndr] => some (thenExpr .uponError f sndr)
    | _ => none
  | .uponStopped => fun args => match args with
    | [f, sndr] => some (thenExpr .uponStopped f sndr)
    | _ => none
  | .letValue => fun args => match args with
    | [f, sndr] => some (letExpr .letValue f sndr)
    | _ => none
  | .letError => fun args => match args with
    | [f, sndr] => some (letExpr .letError f sndr)
    | _ => none
  | .letStopped => fun args => match args with
    | [f, sndr] => some (letExpr .letStopped f sndr)
    | _ => none
  | .bulk => fun args => match args with
    | [policy, shape, f, sndr] => some (bulkExpr .bulk policyCopyable policy shape f sndr)
    | _ => none
  | .bulkChunked => fun args => match args with
    | [policy, shape, f, sndr] => some (bulkExpr .bulkChunked policyCopyable policy shape f sndr)
    | _ => none
  | .bulkUnchunked => fun args => match args with
    | [policy, shape, f, sndr] => some (bulkExpr .bulkUnchunked policyCopyable policy shape f sndr)
    | _ => none
  | .whenAll => fun sndrs => match sndrs with
    | [] => none
    | sndr :: sndrs' => some (whenAllExpr (sndr :: sndrs'))
  | .whenAllWithVariant => fun sndrs => match sndrs with
    | [] => none
    | sndr :: sndrs' => some (whenAllWithVariantExpr (sndr :: sndrs'))

/-- [exec.adapt.general]/1: with no arguments no adaptor is well-formed
(`when_all` and `when_all_with_variant` take a non-empty pack). -/
theorem Adaptor.expr_nil (policyCopyable : Bool) (a : Adaptor) : a.expr policyCopyable [] = none := by
  cases a <;> rfl

set_option linter.unusedSimpArgs false in
theorem Adaptor.expr_isProductType (policyCopyable : Bool) : ∀ (a : Adaptor) (args : List Ty) (S : Ty),
    a.expr policyCopyable args = some S → ∃ d c, S = .productType a.tag d c := by
  intro a
  cases a <;> intro args S h <;>
    simp only [Adaptor.tag, ThenCpo.tag, LetCpo.tag, BulkAlgo.tag, Adaptor.expr] at h ⊢ <;>
    match args with
    | [] => first | exact ⟨_, _, (Option.some.inj h).symm⟩ | simp at h
    | [_] => first
        | exact ⟨_, _, (Option.some.inj h).symm⟩
        | (simp only [unstoppableExpr, writeEnvExpr, onExpr2, startsOnExpr, continuesOnExpr, scheduleFromExpr,
            thenExpr, letExpr, makeSenderTy] at h; exact ⟨_, _, (Option.some.inj h).symm⟩)
        | simp at h
    | [_, _] => first
        | exact ⟨_, _, (Option.some.inj h).symm⟩
        | (simp only [unstoppableExpr, writeEnvExpr, onExpr2, startsOnExpr, continuesOnExpr, scheduleFromExpr,
            thenExpr, letExpr, makeSenderTy] at h; exact ⟨_, _, (Option.some.inj h).symm⟩)
        | simp at h
    | [_, _, _] => first | exact ⟨_, _, (Option.some.inj h).symm⟩ | simp at h
    | [_, _, _, _] => first
        | exact ⟨_, _, (Option.some.inj h).symm⟩
        | (simp only [bulkExpr, makeSenderTy] at h; exact ⟨_, _, (Option.some.inj h).symm⟩)
        | simp at h
    | _ :: _ :: _ :: _ :: _ :: _ => first | exact ⟨_, _, (Option.some.inj h).symm⟩ | simp at h

/-! ## Completion schedulers and domains of a parent sender -/

/-- The execution agent evaluating the events at a position of a trace: the
agent execution was last transferred to, or a child was last started on;
initially the agent on which `start` was called ([exec.async.ops]). -/
def agentCompletionsAux (a : Agent) : Trace → List (Agent × CompletionTag)
  | [] => []
  | .completion tag _ :: t => (a, tag) :: agentCompletionsAux a t
  | .transfer a' :: t => agentCompletionsAux a' t
  | .startOn _ a' :: t => agentCompletionsAux a' t
  | _ :: t => agentCompletionsAux a t

/-- The completion operations of a trace, each with the execution agent that
evaluates it. -/
def agentCompletions (t : Trace) : List (Agent × CompletionTag) :=
  agentCompletionsAux .current t

/-- The completion operations of an asynchronous operation with tag `T`,
with their agents. -/
def completionsWithTag (op : List Trace) (T : CompletionTag) : List Agent :=
  (op.flatMap agentCompletions).filterMap (fun c => if c.2 == T then some c.1 else none)

/-- The pack `Ds_T` of [exec.snd.general]/3: the domain tags of the
execution agents that could potentially evaluate a completion with tag `T`,
without duplicates. -/
def completionDomainTags (agentDomain : Agent → Ty) (op : List Trace) (T : CompletionTag) : List Ty :=
  ((completionsWithTag op T).map agentDomain).eraseDups

/-- `COMMON-DOMAIN<Ds...>` ([exec.snd.expos]): the common type of the domain
tags, or `indeterminate_domain<Ds...>` where that is ill-formed. -/
def commonDomain : List Ty → Option Ty
  | [] => none
  | [d] => some d
  | d :: ds => ds.foldl (fun acc d' => acc.bind (fun D => commonDomainType D d')) (some d)

theorem commonDomain_pair (d d' : Ty) : commonDomain [d, d'] = commonDomainType d d' := by
  simp only [commonDomain, List.foldl_cons, List.foldl_nil, Option.bind_some]

theorem commonDomain_indeterminate (ds ds' : List Ty) :
    commonDomain [indeterminateDomainTy ds, indeterminateDomainTy ds'] =
      some (indeterminateDomainTy ((ds ++ ds').eraseDups)) := by
  rw [commonDomain_pair, commonDomainType_indeterminate]

/-- [exec.snd.general]/3, as applied to a parent sender by
[exec.adapt.general]/3: `get_completion_domain<T>(get_env(sndr), env)` is
ill-formed if no completion operation with tag `T` is potentially evaluated;
otherwise it has type `COMMON-DOMAIN<Ds_T...>`. -/
def parentCompletionDomain (agentDomain : Agent → Ty) (op : List Trace) (T : CompletionTag) :
    Option Ty :=
  match completionDomainTags agentDomain op T with
  | [] => none
  | ds => commonDomain ds

theorem parentCompletionDomain_none_of_noCompletions (agentDomain : Agent → Ty) (op : List Trace)
    (T : CompletionTag) (h : completionsWithTag op T = []) : parentCompletionDomain agentDomain op T = none := by
  simp only [parentCompletionDomain, completionDomainTags, h, List.map_nil, List.eraseDups_nil]

/-- A well-formed completion domain implies that some completion operation
with that tag is potentially evaluated. -/
theorem parentCompletionDomain_completions_nonempty (agentDomain : Agent → Ty) (op : List Trace)
    (T : CompletionTag) {D : Ty} (h : parentCompletionDomain agentDomain op T = some D) :
    completionsWithTag op T ≠ [] := by
  intro hnil
  simp only [parentCompletionDomain, completionDomainTags, hnil, List.map_nil, List.eraseDups_nil] at h
  exact absurd h (by simp)

/-- With completions on agents of domains `d :: ds`, the completion domain is
`COMMON-DOMAIN` of that list. -/
theorem parentCompletionDomain_eq_commonDomain (agentDomain : Agent → Ty) (op : List Trace)
    (T : CompletionTag) {d : Ty} {ds : List Ty}
    (h : completionDomainTags agentDomain op T = d :: ds) :
    parentCompletionDomain agentDomain op T = commonDomain (d :: ds) := by
  simp only [parentCompletionDomain, h]

/-- When every completion with tag `T` is evaluated on agents of one domain
`D`, the completion domain is `D`. -/
theorem parentCompletionDomain_single (agentDomain : Agent → Ty) (op : List Trace)
    (T : CompletionTag) (D : Ty) (hex : ∃ a, a ∈ completionsWithTag op T)
    (h : ∀ a ∈ completionsWithTag op T, agentDomain a = D) : parentCompletionDomain agentDomain op T = some D := by
  simp only [parentCompletionDomain, completionDomainTags, List.map_congr_left h, List.map_const']
  cases hl : (completionsWithTag op T).length with
  | zero =>
      cases h' : completionsWithTag op T with
      | nil =>
          obtain ⟨a, ha⟩ := hex
          rw [h'] at ha
          exact absurd ha (List.not_mem_nil)
      | cons a rest =>
          exact absurd ((congrArg List.length h').symm.trans hl) (Nat.succ_ne_zero rest.length)
  | succ n =>

    rw [List.replicate_succ]
    rw [List.eraseDups_cons]
    have hf : (List.replicate n D).filter (fun b => !(b == D)) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro b hb
      simp only [List.mem_replicate] at hb
      simp [hb]
    rw [hf]
    rfl

/-- [exec.snd.general]/4, as applied to a parent sender by
[exec.adapt.general]/3: `get_completion_scheduler<T>(get_env(sndr), env)` is
well-formed with the value `sch` if all completion operations with tag `T`
happen on execution agents associated with `sch`; otherwise ill-formed. -/
def parentCompletionScheduler (agentScheduler : Agent → Option Scheduler) (op : List Trace)
    (T : CompletionTag) : Option Scheduler :=
  match completionsWithTag op T with
  | [] => none
  | a :: rest =>
      match agentScheduler a with
      | some sch => if rest.all (fun a' => agentScheduler a' == some sch) then some sch else none
      | none => none

theorem parentCompletionScheduler_all (agentScheduler : Agent → Option Scheduler) (op : List Trace)
    (T : CompletionTag) (sch : Scheduler) (hex : ∃ a, a ∈ completionsWithTag op T)
    (h : ∀ a ∈ completionsWithTag op T, agentScheduler a = some sch) :
    parentCompletionScheduler agentScheduler op T = some sch := by
  cases hl : completionsWithTag op T with
  | nil =>
      obtain ⟨a, ha⟩ := hex
      rw [hl] at ha
      exact absurd ha (List.not_mem_nil)
  | cons a rest =>
      have ha : a ∈ completionsWithTag op T := by rw [hl]; exact List.mem_cons_self
      simp only [parentCompletionScheduler, hl, h a ha]
      have hrest : rest.all (fun a' => agentScheduler a' == some sch) = true := by
        rw [List.all_eq_true]
        intro a' ha'
        have ha'' : a' ∈ completionsWithTag op T := by rw [hl]; exact List.mem_cons_of_mem a ha'
        rw [h a' ha'']; simp
      rw [hrest]
      rfl
theorem parentCompletionScheduler_none_of_noCompletions (agentScheduler : Agent → Option Scheduler)
    (op : List Trace) (T : CompletionTag) (h : completionsWithTag op T = []) :
    parentCompletionScheduler agentScheduler op T = none := by
  have hn : parentCompletionScheduler agentScheduler op T = none := by simp only [parentCompletionScheduler, h]
  exact hn

/-- The implementation of an adaptor determines its completion scheduler and
domain queries from the semantics of the algorithm: the traces of the
operation and the agents' domains and schedulers. -/
def AdaptorImpl.fromSemantics (build : List Ty → Ty) (sigsOf : List (List Sig) → List Sig)
    (agentDomain : Agent → Ty) (agentScheduler : Agent → Option Scheduler) (op : List Trace) :
    AdaptorImpl :=
  ⟨build, fun _ => [], parentCompletionScheduler agentScheduler op, parentCompletionDomain agentDomain op,
    sigsOf⟩

theorem AdaptorImpl.fromSemantics_scheduler (build : List Ty → Ty) (sigsOf : List (List Sig) → List Sig)
    (agentDomain : Agent → Ty) (agentScheduler : Agent → Option Scheduler) (op : List Trace)
    (es : List Env) (T : CompletionTag) :
    (parentEnv (AdaptorImpl.fromSemantics build sigsOf agentDomain agentScheduler op) es).query
        (.getCompletionScheduler T) = (parentCompletionScheduler agentScheduler op T).map .scheduler := by
  simp only [parentEnv_completionScheduler, AdaptorImpl.fromSemantics]

theorem AdaptorImpl.fromSemantics_domain (build : List Ty → Ty) (sigsOf : List (List Sig) → List Sig)
    (agentDomain : Agent → Ty) (agentScheduler : Agent → Option Scheduler) (op : List Trace)
    (es : List Env) (T : CompletionTag) :
    (parentEnv (AdaptorImpl.fromSemantics build sigsOf agentDomain agentScheduler op) es).query
        (.getCompletionDomain T) = (parentCompletionDomain agentDomain op T).map .domain := by
  simp only [parentEnv_completionDomain, AdaptorImpl.fromSemantics]

/-! ### The example of [exec.snd.general]/3–4: `then(sndr, fn)` -/

/-- Whether an outcome returned (rather than threw). -/
def Outcome.isReturned : Outcome α → Bool
  | .returned _ => true
  | .threw _ => false

/-- The traces of `then(sndr, fn)` for a child trace ending in a completion
operation: the `set-cpo` completion is replaced by `impls-for<then-cpo>::complete`
([exec.then]/4), with the outcome of invoking `fn` on the datums; other
completions are forwarded unchanged. -/
def thenParentTraceAux (c : ThenCpo) (fnOutcome : List Val → Outcome Val) : Trace → Trace
  | [] => []
  | e :: t =>
      match t with
      | [] => match e with
        | .completion tag args => thenComplete c tag args (fnOutcome args)
        | _ => [e]
      | _ :: _ => e :: thenParentTraceAux c fnOutcome t

/-- See `thenParentTraceAux`. -/
def thenParentTrace (c : ThenCpo) (fnOutcome : List Val → Outcome Val) (child : Trace) : Trace :=
  thenParentTraceAux c fnOutcome child

theorem thenParentTrace_cons (c : ThenCpo) (fnOutcome : List Val → Outcome Val) (e e' : Event) (t : Trace) :
    thenParentTrace c fnOutcome (e :: e' :: t) = e :: thenParentTraceAux c fnOutcome (e' :: t) := rfl

theorem thenParentTrace_nil (c : ThenCpo) (fnOutcome : List Val → Outcome Val) : thenParentTrace c fnOutcome [] = [] := rfl

theorem thenParentTraceAux_completion (c : ThenCpo) (fnOutcome : List Val → Outcome Val) (tag : CompletionTag)
    (args : List Val) :
    thenParentTraceAux c fnOutcome [.completion tag args] = thenComplete c tag args (fnOutcome args) := rfl

/-- The child's completion agent is preserved by `then`: when `fn` returns,
the parent's value completion is evaluated on the agent that evaluated the
child's `set-cpo` completion. -/
theorem agentCompletions_thenParentTrace_returned (c : ThenCpo) (fnOutcome : List Val → Outcome Val)
    (a : Agent) (args : List Val) (v : Val) (ho : fnOutcome args = .returned v) :
    agentCompletions (thenParentTrace c fnOutcome (.transfer a :: [.completion c.setTag args])) =
      [(a, .setValue)] := by
  rw [thenParentTrace_cons, thenParentTraceAux_completion, ho]
  simp [thenComplete, agentCompletions, agentCompletionsAux, trySetValue]

/-- The child's completion agent is preserved by `then`: when `fn` throws,
the parent's error completion is evaluated on the agent that evaluated the
child's `set-cpo` completion. -/
theorem agentCompletions_thenParentTrace_threw (c : ThenCpo) (fnOutcome : List Val → Outcome Val)
    (a : Agent) (args : List Val) (e : Exn) (ho : fnOutcome args = .threw e) :
    agentCompletions (thenParentTrace c fnOutcome (.transfer a :: [.completion c.setTag args])) =
      [(a, .setError)] := by
  rw [thenParentTrace_cons, thenParentTraceAux_completion, ho]
  simp [thenComplete, agentCompletions, agentCompletionsAux, trySetValue]

/-- Forwarded completions keep their agent. -/
theorem agentCompletions_thenParentTrace_other (c : ThenCpo) (fnOutcome : List Val → Outcome Val)
    (a : Agent) {tag : CompletionTag} (h : tag ≠ c.setTag) (args : List Val) :
    agentCompletions (thenParentTrace c fnOutcome (.transfer a :: [.completion tag args])) =
      [(a, tag)] := by
  rw [thenParentTrace_cons, thenParentTraceAux_completion, thenComplete_other c h]
  simp [agentCompletions, agentCompletionsAux]

/-- The agents of the example of [exec.snd.general]/4, each associated with
the scheduler of its id. -/
def thenExampleAgentScheduler : Agent → Option Scheduler
  | .of n => some { id := n, scheduleResult := .void, domain := defaultDomainTy }
  | _ => none

/-- The asynchronous operation of `then(sndr, fn)` in the example: `sndr`
completes `set_value` on an agent of `schA` (where `fn` either returns or
throws) and `set_error` on an agent of `schB`. -/
def thenExampleOp (schA schB : Scheduler) : List Trace :=
  [ [.transfer (.of schA.id), .completion .setValue [.bool true]],
    [.transfer (.of schA.id), .completion .setError [.exn .badAlloc]],
    [.transfer (.of schB.id), .completion .setError [.exn .badAlloc]] ]

theorem completionsWithTag_thenExample_setValue (schA schB : Scheduler) (T : CompletionTag)
    (hT : T = .setValue) : completionsWithTag (thenExampleOp schA schB) T = [.of schA.id] := by
  subst hT
  simp [completionsWithTag, thenExampleOp, agentCompletions, agentCompletionsAux]

theorem completionsWithTag_thenExample_setError (schA schB : Scheduler) (T : CompletionTag)
    (hT : T = .setError) : completionsWithTag (thenExampleOp schA schB) T = [.of schA.id, .of schB.id] := by
  subst hT
  simp [completionsWithTag, thenExampleOp, agentCompletions, agentCompletionsAux]

/-- The example: `sndr2 = then(sndr, fn)` has the same `set_value` completion
scheduler as `sndr`; with a potentially throwing `fn`, its `set_error`
completions happen on the agents of two different schedulers, so it reports
no `set_error` completion scheduler. -/
theorem then_example_scheduler (schA schB : Scheduler) (hne : schA.id ≠ schB.id) :
    parentCompletionScheduler thenExampleAgentScheduler (thenExampleOp schA schB) .setValue =
        thenExampleAgentScheduler (.of schA.id) ∧
      parentCompletionScheduler thenExampleAgentScheduler (thenExampleOp schA schB) .setError = none := by
  constructor
  · refine parentCompletionScheduler_all _ _ _ _ ?_ ?_
    · exact ⟨.of schA.id, by rw [completionsWithTag_thenExample_setValue _ _ _ rfl]; exact List.mem_cons_self⟩
    · intro a ha
      rw [completionsWithTag_thenExample_setValue _ _ _ rfl] at ha
      have h : a = .of schA.id := List.mem_singleton.mp ha
      rw [h]; rfl
  · simp only [parentCompletionScheduler, completionsWithTag_thenExample_setError]
    have hb : ([Agent.of schB.id].all fun a' => thenExampleAgentScheduler a' ==
        some { scheduleResult := Ty.void, domain := defaultDomainTy, id := schA.id }) = false := by
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [Bool.eq_false_iff]
      intro h
      simp only [beq_iff_eq, thenExampleAgentScheduler, Option.some.injEq, Scheduler.mk.injEq] at h
      exact hne h.2.2.symm
    rw [show thenExampleAgentScheduler (Agent.of schA.id) =
      some { scheduleResult := Ty.void, domain := defaultDomainTy, id := schA.id } from rfl]
    dsimp only []
    rw [hb]
    rfl

/-- The `set_error` completion domain of the example is `COMMON-DOMAIN` of
the two agents' domain tags ([exec.snd.general]/3). -/
theorem then_example_domain (schA schB : Scheduler) (domains : Nat → Ty) :
    parentCompletionDomain (fun a => match a with | .of n => domains n | _ => defaultDomainTy)
      (thenExampleOp schA schB) .setError =
        commonDomain ([domains schA.id, domains schB.id].eraseDups) := by
  simp only [parentCompletionDomain, completionDomainTags, completionsWithTag_thenExample_setError _ _ _ rfl,
    List.map_cons, List.map_nil]
  cases h : [domains schA.id, domains schB.id].eraseDups <;> rfl

/-! ## Recommended practice ([exec.adapt.general]/3) -/

/-- [exec.adapt.general]/3 (Recommended): implementations should use the
completion signatures of the adaptors to communicate type errors to users and
to propagate any such type errors from child senders. A `check-types`
satisfies the recommendation if, whenever the completion signatures of a child
sender cannot be computed in the environment, it throws (so that the parent's
`get_completion_signatures` reports the error rather than succeeding). -/
def PropagatesChildTypeErrors (ti : TypeInfo) (fuel : Nat)
    (child : Ty → Option Ty) (checkTypes : Ty → List Ty → CheckResult) : Prop :=
  ∀ Sndr envs c, child Sndr = some c →
    (¬ ∃ cs, completionSignaturesOf ti fuel c envs = some cs) → checkTypes Sndr envs ≠ .ok

/-- `then`, `upon_error` and `upon_stopped` propagate their child's type
errors. -/
theorem thenCheckTypes_propagates (ti : TypeInfo) (fuel : Nat) (c : ThenCpo) :
    PropagatesChildTypeErrors ti fuel (ti.childType · 0) (thenCheckTypes ti fuel c) := by
  intro Sndr envs c hc hno
  simp only [thenCheckTypes, hc, Option.getD_some]
  cases h : completionSignaturesOf ti fuel c envs with
  | none => intro hok; exact CheckResult.noConfusion hok
  | some cs => exact absurd ⟨cs, h⟩ hno

/-- `let_value`, `let_error` and `let_stopped` propagate their child's type
errors. -/
theorem letCheckTypes_propagates (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (envTys : List Ty) :
    PropagatesChildTypeErrors ti fuel (ti.childType · 0) (fun S envs => letCheckTypes ti fuel c S envs envTys) := by
  intro Sndr envs c hc hno
  simp only [letCheckTypes, hc, Option.getD_some]
  cases h : completionSignaturesOf ti fuel c envs with
  | none => intro hok; exact CheckResult.noConfusion hok
  | some cs => exact absurd ⟨cs, h⟩ hno

/-- The bulk algorithms propagate their child's type errors. -/
theorem bulkCheckTypes_propagates (ti : TypeInfo) (fuel : Nat) (inv : Ty → List Ty → Bool) :
    PropagatesChildTypeErrors ti fuel (ti.childType · 0) (bulkCheckTypes ti fuel · · inv) := by
  intro Sndr envs c hc hno
  simp only [bulkCheckTypes, hc, Option.getD_some]
  cases h : completionSignaturesOf ti fuel c envs with
  | none => intro hok; exact CheckResult.noConfusion hok
  | some cs => exact absurd ⟨cs, h⟩ hno

/-- `continues_on` propagates the type errors of both its children: the
scheduled sender and the child sender. -/
theorem completionSignaturesOf_of_sigs {ti : TypeInfo} {fuel : Nat} {c : Ty} {envs : List Ty} {cs : List Sig}
    (h : getCompletionSignatures ti fuel c envs = some (.sigs cs)) :
    completionSignaturesOf ti fuel c envs = some cs := by
  simp only [completionSignaturesOf, h]

/-- `continues_on` propagates the type errors of its child sender: when the
child's completion signatures in the environment cannot be computed,
`check-types` throws. -/
theorem continuesOnCheckTypes_propagates (ti : TypeInfo) (fuel : Nat) :
    PropagatesChildTypeErrors ti fuel (ti.childType · 0) (continuesOnCheckTypes ti fuel) := by
  intro Sndr envs c hc hno
  cases hr : ti.scheduleResult ((ti.dataType Sndr).getD Ty.void) with
  | none =>
      simp only [continuesOnCheckTypes, hr]
      intro hok; exact CheckResult.noConfusion hok
  | some r =>
      simp only [continuesOnCheckTypes, hr]
      cases h : getCompletionSignatures ti fuel r envs with
      | none => intro hok; exact CheckResult.noConfusion hok
      | some o =>
        cases o with
        | throwsDependent => intro hok; exact CheckResult.noConfusion hok
        | throwsUnspecified => intro hok; exact CheckResult.noConfusion hok
        | sigs _ =>
          simp only [hc]
          cases h2 : getCompletionSignatures ti fuel c envs with
          | none => intro hok; exact CheckResult.noConfusion hok
          | some o2 =>
            cases o2 with
            | throwsDependent => intro hok; exact CheckResult.noConfusion hok
            | throwsUnspecified => intro hok; exact CheckResult.noConfusion hok
            | sigs cs => exact absurd ⟨cs, completionSignaturesOf_of_sigs h2⟩ hno

end CppStd.Exec.Part02
