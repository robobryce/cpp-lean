import CppStd.Exec.Part01.Queries

/-!
# [exec.sched] Schedulers
-/

namespace CppStd.Exec.Part01

/-! ## The `scheduler` concept ([exec.sched]/1) -/

/-- A scheduler type's `schedule` function: a schedule-expression `schedule(sch)` yields a
sender, or is ill-formed / throws. -/
abbrev ScheduleFn := Env → Res Sender

/-- [exec.sched]/1: `schedule(sch)` is a valid schedule expression whose result is a sender
with well-formed completion signatures. -/
def ScheduleFn.Valid (schedule : ScheduleFn) (sch : Env) : Prop :=
  ∃ s, schedule sch = Res.pure s ∧ (s.sigs Env.empty).wellFormed = true

/-- `sender_in<schedule_result_t<Sch>, Env>` ([exec.sched]/2): the schedule result's
completion signatures are well-formed in `Env`. -/
def ScheduleFn.senderIn (schedule : ScheduleFn) (sch : Env) (env : Env) : Prop :=
  ∃ s, schedule sch = Res.pure s ∧ (s.sigs env).wellFormed = true

/-- [exec.sched]/1: the `scheduler` concept, with the concept's type-level requirements
(`scheduler_concept`, `queryable`, `equality_comparable`, `copyable`) given as predicates on
the scheduler's type and the expression requirements given on the scheduler object. -/
structure ModelsScheduler (schedule : ScheduleFn)
    (hasSchedulerConcept : Ty → Bool) (destructible : Ty → Bool)
    (equalityComparable : Ty → Bool) (copyable : Ty → Bool)
    (beq : Env → Env → Bool) (sch : Env) : Prop where
  /-- `derived_from<typename remove_cvref_t<Sch>::scheduler_concept, scheduler_tag>` -/
  conceptTag : hasSchedulerConcept sch.ty = true
  /-- `queryable<Sch>` -/
  queryable : ModelsQueryable destructible sch
  /-- `{ schedule(std::forward<Sch>(sch)) } -> sender` -/
  schedule : schedule.Valid sch
  /-- `{ get_forward_progress_guarantee(sch) } -> same_as<forward_progress_guarantee>` -/
  progress : ∃ g, getForwardProgressGuarantee sch = Res.pure (Value.progress g)
  /-- `equality_comparable<remove_cvref_t<Sch>>`: `sch1 == sch2` is well-formed and has type `bool` -/
  equalityComparable : equalityComparable sch.ty = true
  /-- `copyable<remove_cvref_t<Sch>>` -/
  copyable : copyable sch.ty = true

/-- A scheduler object that answers `get_forward_progress_guarantee` and `get_domain`
satisfies the object-level requirements when its type carries the concept tag. -/
theorem modelsScheduler_of_queryEnv (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool)
    (s : Scheduler) (hcs : schedule.Valid (Scheduler.queryEnv s))
    (hq : ModelsQueryable destructible (Scheduler.queryEnv s))
    (ht : hasSchedulerConcept (Scheduler.queryEnv s).ty = true)
    (he : equalityComparable (Scheduler.queryEnv s).ty = true)
    (hc : copyable (Scheduler.queryEnv s).ty = true) :
    ModelsScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq (Scheduler.queryEnv s) :=
  ⟨ht, hq, hcs, ⟨s.progress, getForwardProgressGuarantee_of_schedulerEnv s⟩, he, hc⟩

/-! ## Requirements on scheduler operations ([exec.sched]/3–/4) -/

/-- [exec.sched]/3: no operation required by `copyable` and `equality_comparable`, nor a
scheduler's `schedule` function, exits via an exception. -/
def SchedulerNoExceptions (schedule : ScheduleFn) (copyAndEqOps : Env → List (Res Value)) (sch : Env) : Prop :=
  (schedule sch).exitsWithException = false ∧
    ∀ r ∈ copyAndEqOps sch, r.exitsWithException = false

/-- [exec.sched]/3: none of these operations introduces a data race as a result of potentially
concurrent invocations from different threads; `racesWith` tells whether two evaluations
conflict ([intro.races]). -/
def SchedulerNoDataRaces (opsOf : Env → List Nat) (racesWith : Nat → Nat → Bool) (sch : Env) : Prop :=
  ∀ a ∈ opsOf sch, ∀ b ∈ opsOf sch, a ≠ b → racesWith a b = false

/-- A scheduler whose operations are all distinct and race-free satisfies the requirement. -/
theorem schedulerNoDataRaces_of_irreflexive (opsOf : Env → List Nat) (racesWith : Nat → Nat → Bool)
    (sch : Env) (h : ∀ a ∈ opsOf sch, ∀ b ∈ opsOf sch, racesWith a b = false) :
    SchedulerNoDataRaces opsOf racesWith sch := by
  intro a ha b hb _
  exact h a ha b hb

/-- [exec.sched]/4: `sch1 == sch2` is `true` only if both share the same associated execution resource. -/
def SchedulerEqualitySound (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool) (destructible : Ty → Bool)
    (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool) (sch : Env)
    (_models : ModelsScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch) :
    Prop :=
    ∀ s₁ s₂ : Scheduler, s₁.resource ≠ s₂.resource →
      beq (Scheduler.queryEnv s₁) (Scheduler.queryEnv s₂) = false

/-- Equality of scheduler values (same resource and index). -/
def Scheduler.valueBeq (a b : Env) : Bool :=
  match a.scheduler?, b.scheduler? with
  | some s₁, some s₂ => decide (s₁ = s₂)
  | _, _ => false

/-- [exec.sched]/4: comparing scheduler values by their resource and index is sound: equal
schedulers share their resource. -/
theorem schedulerEqualitySound_valueBeq (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool)
    (s : Scheduler) (hcs : schedule.Valid (Scheduler.queryEnv s))
    (hq : ModelsQueryable destructible (Scheduler.queryEnv s))
    (ht : hasSchedulerConcept (Scheduler.queryEnv s).ty = true)
    (he : equalityComparable (Scheduler.queryEnv s).ty = true)
    (hc : copyable (Scheduler.queryEnv s).ty = true) :
    SchedulerEqualitySound schedule hasSchedulerConcept destructible equalityComparable copyable Scheduler.valueBeq (Scheduler.queryEnv s)
      (modelsScheduler_of_queryEnv schedule hasSchedulerConcept destructible equalityComparable copyable
        Scheduler.valueBeq s hcs hq ht he hc) := by
  intro s₁ s₂ hres
  simp only [Scheduler.valueBeq, Scheduler.queryEnv_scheduler]
  cases hb : decide (s₁ = s₂) with
  | false => rfl
  | true =>
      have h : s₁ = s₂ := of_decide_eq_true hb
      exact absurd (congrArg Scheduler.resource h) hres

/-! ## Completion scheduler and domain of `schedule(sch)` ([exec.sched]/5–/6) -/

/-- `completion_signatures<set_value_t()>`. -/
def csValue : CompletionSignatures := { sigs := [{ tag := .setValue, args := [] }] }

/-- [exec.async.ops]/2, [exec.sched]/1: the sender returned by `schedule(sch)` for a scheduler
value `s`: it carries the scheduler's queryable object as attributes, completes with a unit
value, and its operations run on `s`'s resource. -/
def Scheduler.scheduleEnv (s : Scheduler) : Env :=
  { Scheduler.queryEnv s with
    query := fun tag args =>
      if tag = QueryTag.getCompletionScheduler .setValue then Res.pure (Value.scheduler s)
      else (Scheduler.queryEnv s).query tag args
    queryConst := fun tag args =>
      if tag = QueryTag.getCompletionScheduler .setValue then Res.pure (Value.scheduler s)
      else (Scheduler.queryEnv s).queryConst tag args }

theorem Scheduler.scheduleEnv_valueScheduler (s : Scheduler) (args : List Value) :
    (s.scheduleEnv).query (.getCompletionScheduler .setValue) args = Res.pure (Value.scheduler s) := by
  simp only [Scheduler.scheduleEnv, ite_true]

/-- The schedule sender's attributes answer the value completion scheduler query with the
scheduler itself, as [exec.sched]/5 requires. -/
def Scheduler.scheduleSender (s : Scheduler) : Sender :=
  { attrs := s.scheduleEnv
    sigs := fun _ => Res.pure csValue
    connect := fun rcvr => { rcvr := rcvr, completionSchedulers := fun _ => [s], startResource? := some s.resource } }

/-- [exec.async.ops]/11: an asynchronous operation completes on completion scheduler `sch`
for disposition `d` when `sch` is the scheduler associated with the operation for `d`. -/
def CompletesOnCompletionScheduler (op : OperationState) (d : Disposition) (sch : Scheduler) : Prop :=
  op.completionSchedulers d = [sch]

/-- [exec.sched]/5: an operation produced by a schedule sender completes, for every disposition,
on the scheduler that produced the sender. -/
theorem scheduleSender_completesOn (s : Scheduler) (rcvr : Receiver) (d : Disposition) :
    CompletesOnCompletionScheduler ((s.scheduleSender).connect rcvr) d s := rfl

/-- The table of queryable objects keyed by type, holding the attributes of the schedule result. -/
def scheduleAttrsLookup (schedule : ScheduleFn) (sch : Scheduler) : Ty → Option Env :=
  fun ty => match (schedule (Scheduler.queryEnv sch)).value? with
    | some s => if s.attrs.ty = ty then some s.attrs else none
    | none => none

theorem scheduleAttrsLookup_self (schedule : ScheduleFn) (sch : Scheduler) (s : Sender)
    (h : schedule (Scheduler.queryEnv sch) = Res.pure s) : scheduleAttrsLookup schedule sch s.attrs.ty = some s.attrs := by
  simp [scheduleAttrsLookup, h, Res.value?, Res.pure]

/-- [exec.sched]/5: if `get_completion_scheduler<set_value_t>(get_env(schedule(sch)))` is
well-formed, it compares equal to `sch`. -/
def ScheduleCompletionSchedulerEq (schedule : ScheduleFn) (sch : Scheduler) : Prop :=
  ∀ s, schedule (Scheduler.queryEnv sch) = Res.pure s →
    (getCompletionSchedulerWith (scheduleAttrsLookup schedule sch) .setValue (Res.pure (Value.other s.attrs.ty)) []).value? = some (Value.scheduler sch) ∨
      getCompletionSchedulerWith (scheduleAttrsLookup schedule sch) .setValue (Res.pure (Value.other s.attrs.ty)) [] = Res.illFormed

/-- [exec.sched]/5: a schedule sender whose attributes answer `get_completion_scheduler<set_value_t>`
with `sch` itself meets the requirement. -/
theorem scheduleCompletionSchedulerEq_of_attrs (schedule : ScheduleFn) (sch : Scheduler)
    (h : ∀ s, schedule (Scheduler.queryEnv sch) = Res.pure s →
      s.attrs.queryConst (.getCompletionScheduler .setValue) [] = Res.pure (Value.scheduler sch)) :
    ScheduleCompletionSchedulerEq schedule sch := by
  intro s hs
  left
  have hq : tryQueryEnvs s.attrs (.getCompletionScheduler .setValue) [] = Res.pure (Value.scheduler sch) := by
    simp only [tryQueryEnvs_nil, tryQuery, Env.asConst]; rw [h s hs]; simp only [Res.pure]
  rw [getCompletionSchedulerWith_of_table _ _ _ _ (scheduleAttrsLookup_self _ _ _ hs) hq]
  rfl

/-- [exec.sched]/6: `get_completion_domain<T>(sch, envs...)` and
`get_completion_domain<T>(get_env(schedule(sch)), envs...)` are both ill-formed or both
well-formed with the same type; likewise for `get_completion_scheduler<T>` with the same value. -/
def ScheduleQueriesAgree (schedule : ScheduleFn) (sch : Scheduler) (s : Sender) (envs : List Env) : Prop :=
  let lookup := scheduleAttrsLookup schedule sch
  (∀ t : Option CompletionTag,
      getCompletionDomain t (Res.pure (Value.scheduler sch)) envs =
        getCompletionDomain t (tryQueryValueWith lookup (Res.pure (Value.other s.attrs.ty)) (.getCompletionDomain t) envs) envs) ∧
    (∀ t : CompletionTag,
      getCompletionScheduler t (Res.pure (Value.scheduler sch)) envs =
        getCompletionSchedulerWith lookup t (Res.pure (Value.other s.attrs.ty)) envs)

theorem Res.value?_pure {α : Type} (a : α) : (Res.pure a).value? = some a := rfl

theorem Res.asScheduler_bind (s : Scheduler) : ((Res.pure (Value.scheduler s)).value? >>= (·.asScheduler)) = some s :=
  rfl

/-- `tryQueryEnvs o tag []` for an object answering nothing. -/
theorem tryQueryEnvs_of_noAnswer (o : Env) (tag : QueryTag) (envs : List Env)
    (h : ∀ args, o.queryConst tag args = Res.illFormed) : tryQueryEnvs o tag envs = Res.illFormed := by
  simp only [tryQueryEnvs, envArgs, tryQuery, Env.asConst, Res.illFormed, h]

/-- With an empty pack of environments, a scheduler's completion domain is ill-formed: the
scheduler answers no completion-domain query and the `default_domain` fallback needs `envs...`. -/
theorem getCompletionDomain_of_scheduler_nil (sch : Scheduler) (t : CompletionTag) :
    getCompletionDomain (some t) (Res.pure (Value.scheduler sch)) [] = Res.illFormed := by
  simp only [getCompletionDomain, tryQueryValue_of_scheduler,
    tryQueryEnvs_queryEnv sch (.getCompletionDomain (some t)) [] (by simp) (by simp), Res.asDomain_illFormed,
    Res.wellFormed_illFormed, Bool.false_eq_true, ite_false, getCompletionScheduler_of_scheduler_nil,
    tryQueryValue_of_illFormed, Res.asDomain_illFormed, Bool.false_eq_true, ite_false, Res.asScheduler_bind,
    List.isEmpty_nil, ite_true]

/-- [exec.sched]/6: for an empty pack of environments, a scheduler that answers no query agrees
with a schedule sender whose attributes answer no query: every completion domain and
completion scheduler query is ill-formed on both sides. -/
theorem scheduleQueriesAgree_of_noAttrs (schedule : ScheduleFn) (sch : Scheduler) (s : Sender)
    (h : schedule (Scheduler.queryEnv sch) = Res.pure s)
    (hattrs : ∀ tag args, s.attrs.queryConst tag args = Res.illFormed) :
    ScheduleQueriesAgree schedule sch s [] := by
  have hlookup : scheduleAttrsLookup schedule sch s.attrs.ty = some s.attrs := scheduleAttrsLookup_self _ _ _ h
  refine ⟨?_, ?_⟩ <;> intro t
  · rw [tryQueryValueWith_lookup _ _ _ _ hlookup, tryQueryEnvs_of_noAnswer _ _ _ (hattrs _),
      getCompletionDomain_of_illFormed]
    cases t with
    | none =>
        simp only [getCompletionDomain, tryQueryValue_of_scheduler,
          tryQueryEnvs_queryEnv sch (.getCompletionDomain none) [] (by simp) (by simp),
          Res.asDomain_illFormed, Res.wellFormed_illFormed, Bool.false_eq_true, ite_false,
          tryQueryEnvs_queryEnv sch (.getCompletionDomain (some CompletionTag.setValue)) [] (by simp) (by simp),
          Res.asDomain_illFormed, Res.wellFormed_illFormed, Bool.false_eq_true, ite_false,
          getCompletionScheduler_of_scheduler_nil, tryQueryValue_of_illFormed,
          Res.asScheduler_bind, List.isEmpty_nil, ite_true]
    | some t' => exact getCompletionDomain_of_scheduler_nil sch t'
  · rw [getCompletionScheduler_of_scheduler_nil,
      getCompletionSchedulerWith_of_illFormedQuery _ _ _ _ (by
        rw [tryQueryValueWith_lookup _ _ _ _ hlookup]; exact tryQueryEnvs_of_noAnswer _ _ _ (hattrs _))]
    rfl

/-! ## Destruction and infallibility ([exec.sched]/7–/8) -/

/-- [exec.sched]/7: a scheduler type's destructor shall not block pending completion of any
receivers connected to the sender objects returned from `schedule`. The pending completions of
an operation state are the completions it may still perform; destroying the scheduler must
leave each of them completable with defined behavior. -/
def DestructorNonBlocking (schedule : ScheduleFn) (sch : Env)
    (pending : OperationState → List AsyncResult) : Prop :=
  ∀ s, schedule sch = Res.pure s → ∀ rcvr, ∀ r ∈ pending (s.connect rcvr),
    OpTrace.behaviorClass [OpEvent.start default, OpEvent.complete r, OpEvent.destroy] = BehaviorClass.defined

/-- A schedule sender whose operations complete with a unit value has a non-blocking destructor. -/
theorem destructorNonBlocking_of_valueUnit (schedule : ScheduleFn) (s : Scheduler)
    (pending : OperationState → List AsyncResult)
    (h : schedule (Scheduler.queryEnv s) = Res.pure (s.scheduleSender))
    (hpending : ∀ op, pending op = [AsyncResult.valueUnit]) :
    DestructorNonBlocking schedule (Scheduler.queryEnv s) pending := by
  intro s' hs rcvr r hr
  rw [h] at hs
  simp only [Res.pure, Option.some.injEq, Except.ok.injEq] at hs
  subst hs
  rw [hpending _] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rw [hr]
  exact OpTrace.synchronous_defined AsyncResult.valueUnit default

/-- `completion_signatures<set_value_t(), set_stopped_t()>`. -/
def csValueStopped : CompletionSignatures := { sigs := [{ tag := .setValue, args := [] }, { tag := .setStopped, args := [] }] }

/-- `completion_signatures<set_stopped_t(), set_value_t()>`. -/
def csStoppedValue : CompletionSignatures := { sigs := [{ tag := .setStopped, args := [] }, { tag := .setValue, args := [] }] }

/-- [exec.sched]/8: the exposition-only concept `infallible-scheduler<Sch, Env>`: `schedule` can
only complete with `set_value` unless stop can be requested on `Env`'s stop token. -/
def InfallibleScheduler (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool)
    (sch : Env) (env : Env) (stopTokenOf : Env → StopToken) : Prop :=
  ModelsScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch ∧
    ((∃ s, schedule sch = Res.pure s ∧ s.sigs env = Res.pure csValue) ∨
      ((stopTokenOf env).stoppable = false ∧
        ((∃ s, schedule sch = Res.pure s ∧ s.sigs env = Res.pure csValueStopped) ∨
          (∃ s, schedule sch = Res.pure s ∧ s.sigs env = Res.pure csStoppedValue))))

/-- A schedule sender with signature `set_value_t()` is infallible whatever the environment. -/
theorem infallibleScheduler_of_csValue (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool)
    (sch : Env) (env : Env) (stopTokenOf : Env → StopToken)
    (hm : ModelsScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch)
    (s : Sender) (h : schedule sch = Res.pure s) (hs : s.sigs env = Res.pure csValue) :
    InfallibleScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch env stopTokenOf :=
  ⟨hm, Or.inl ⟨s, h, hs⟩⟩

/-- An infallible scheduler whose environment cannot request stop has a schedule result whose
signatures are among the three permitted sets. -/
theorem infallibleScheduler_signatures (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool)
    (sch : Env) (env : Env) (stopTokenOf : Env → StopToken)
    (h : InfallibleScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch env stopTokenOf) :
    ∃ s, schedule sch = Res.pure s ∧ (s.sigs env = Res.pure csValue ∨ s.sigs env = Res.pure csValueStopped ∨
      s.sigs env = Res.pure csStoppedValue) := by
  rcases h.2 with h1 | h2
  · obtain ⟨s, hs, hsigs⟩ := h1
    exact ⟨s, hs, Or.inl hsigs⟩
  · obtain ⟨_, h3 | h4⟩ := h2
    · obtain ⟨s, hs, hsigs⟩ := h3
      exact ⟨s, hs, Or.inr (Or.inl hsigs)⟩
    · obtain ⟨s, hs, hsigs⟩ := h4
      exact ⟨s, hs, Or.inr (Or.inr hsigs)⟩

/-- An infallible scheduler never completes with `set_error`. -/
theorem infallibleScheduler_noError (schedule : ScheduleFn) (hasSchedulerConcept : Ty → Bool)
    (destructible : Ty → Bool) (equalityComparable : Ty → Bool) (copyable : Ty → Bool) (beq : Env → Env → Bool)
    (sch : Env) (env : Env) (stopTokenOf : Env → StopToken)
    (h : InfallibleScheduler schedule hasSchedulerConcept destructible equalityComparable copyable beq sch env stopTokenOf) :
    ∀ s, schedule sch = Res.pure s → s.sigs env = Res.pure cs → cs.countOf .setError = 0 := by
  intro s hs hcs
  obtain ⟨s', hs', hsigs⟩ := infallibleScheduler_signatures _ _ _ _ _ _ _ _ _ h
  rw [hs'] at hs
  simp only [Res.pure, Option.some.injEq, Except.ok.injEq] at hs
  rw [hs, hcs] at hsigs
  simp only [Res.pure, Option.some.injEq, Except.ok.injEq] at hsigs
  rcases hsigs with h | h | h <;> subst h
  · decide
  · decide
  · decide

/-- [exec.get.compl.sched]/2–/3: for the schedule sender of `s`, the attributes answer
`get_completion_scheduler<set_value_t>` with `s` itself. -/
theorem scheduleSender_completionSchedulerOf (s : Scheduler) :
    (s.scheduleSender).completionSchedulerOf .setValue [] = Res.pure (Value.scheduler s) := by
  refine getCompletionSchedulerWith_of_table _ _ _ _ ((s.scheduleSender).attrsLookup_self) ?_
  rw [tryQueryEnvs_nil]
  unfold tryQuery
  exact Scheduler.scheduleEnv_valueScheduler s []

/-- [exec.sched]/5: the value completion scheduler of a schedule sender compares equal to the
scheduler that produced it. -/
theorem scheduleSender_completionSchedulerOfSender (s : Scheduler)
    (isSender : Sender → Bool) (hs : isSender (s.scheduleSender) = true) :
    CompletionSchedulerOfSender .setValue (s.scheduleSender) [] s isSender :=
  ⟨hs, scheduleSender_completionSchedulerOf s⟩

end CppStd.Exec.Part01
