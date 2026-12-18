import CppStd.Exec.Part02.Factories

/-!
# Sender adaptors: general rules, closure objects, `write_env`, `unstoppable`

[exec.adapt.general], [exec.adapt.obj], [exec.write.env], [exec.unstoppable].
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## [exec.adapt.general] General -/

/-- An environment answering no query: `env<>{}`. -/
def emptyEnv : Env := ⟨fun _ => none⟩

@[simp] theorem emptyEnv_query (q : Query) : emptyEnv.query q = none := rfl

/-- The implementation of a sender adaptor ([exec.adapt.general]/3): how it
builds the parent sender from its arguments, the observable effects of the
construction itself, and what it can determine about the completions of
the resulting asynchronous operation ([exec.snd.general]/3–4). -/
structure AdaptorImpl where
  /-- The type of the parent sender produced from the argument types. -/
  build : List Ty → Ty
  /-- Observable effects of merely constructing the sender, before it is
  connected and started. -/
  constructionEffects : List Ty → Trace
  /-- `get_completion_scheduler<T>(get_env(sndr), env)` for the parent, as
  determined by the algorithm's semantics; `none` when ill-formed. -/
  completionScheduler : CompletionTag → Option Scheduler
  /-- `get_completion_domain<T>(get_env(sndr), env)` for the parent. -/
  completionDomain : CompletionTag → Option Ty
  /-- The parent's completion signatures, computed from the children's
  signatures in the receiver's environment. -/
  sigsOf : List (List Sig) → List Sig
  deriving Inhabited

/-- [exec.adapt.general]/3: a sender adaptor is prohibited from causing
observable effects, apart from moving and copying its arguments, before
the returned sender is connected and `start` is called. -/
def AdaptorImpl.noObservableEffectsBeforeStart (a : AdaptorImpl) : Prop :=
  ∀ args, (a.constructionEffects args).isEmpty

/-- The adaptors specified in this unit construct their senders purely. -/
def AdaptorImpl.pure (build : List Ty → Ty) (sigsOf : List (List Sig) → List Sig) : AdaptorImpl :=
  ⟨build, fun _ => [], fun _ => none, fun _ => none, sigsOf⟩

theorem pure_noObservableEffectsBeforeStart (build : List Ty → Ty) (sigsOf : List (List Sig) → List Sig) :
    (AdaptorImpl.pure build sigsOf).noObservableEffectsBeforeStart := by
  intro args; rfl

/-- [exec.adapt.general]/3: these requirements apply to any function that
the implementation selects for the adaptor, not only to the default. -/
def AppliesToSelectedImplementation (selected : AdaptorImpl → Bool) (req : AdaptorImpl → Prop) : Prop :=
  ∀ a, selected a → req a

/-- [exec.adapt.general]/3: the environment of a parent sender: with a
single child, `FWD-ENV(get_env(sndr))`; with several children, `env<>{}`;
in both cases the completion-scheduler and completion-domain queries are
answered by the algorithm's semantics ([exec.snd.general]/3–4). -/
def parentEnv (a : AdaptorImpl) (childEnvs : List Env) : Env :=
  ⟨fun q =>
    match q with
    | .getCompletionScheduler t => (a.completionScheduler t).map .scheduler
    | .getCompletionDomain t => (a.completionDomain t).map .domain
    | _ => (match childEnvs with
      | [e] => fwdEnv e
      | _ => emptyEnv).query q⟩

theorem parentEnv_single_child (a : AdaptorImpl) (e : Env) {q : Query}
    (hc : ∀ t, q ≠ .getCompletionScheduler t ∧ q ≠ .getCompletionDomain t) :
    (parentEnv a [e]).query q = (fwdEnv e).query q := by
  simp only [parentEnv]; cases q <;> simp_all

theorem parentEnv_many_children (a : AdaptorImpl) (es : List Env) (h : es.length ≠ 1) {q : Query}
    (hc : ∀ t, q ≠ .getCompletionScheduler t ∧ q ≠ .getCompletionDomain t) :
    (parentEnv a es).query q = none := by
  cases es with
  | nil => simp only [parentEnv]; cases q <;> simp_all
  | cons e es =>
    cases es with
    | nil => exact absurd rfl h
    | cons e' es =>
      simp only [parentEnv]
      cases q <;> simp_all

theorem parentEnv_completionScheduler (a : AdaptorImpl) (es : List Env) (t : CompletionTag) :
    (parentEnv a es).query (.getCompletionScheduler t) = (a.completionScheduler t).map .scheduler := by
  simp only [parentEnv]

theorem parentEnv_completionDomain (a : AdaptorImpl) (es : List Env) (t : CompletionTag) :
    (parentEnv a es).query (.getCompletionDomain t) = (a.completionDomain t).map .domain := by
  simp only [parentEnv]

/-- [exec.adapt.general]/3: the completion signatures of a parent sender,
obtained from its children's signatures in the environment. -/
def parentSigs (ti : TypeInfo) (fuel : Nat) (a : AdaptorImpl) (children : List Ty) (envTy : Ty) :
    List Sig :=
  a.sigsOf (children.map (fun c => (completionSignaturesOf ti fuel c [envTy]).getD []))

/-- A sender whose completion signatures do not depend on the environment
(`get_completion_signatures<S>()` is well-formed with the same type,
[exec.snd.general]/2). -/
def EnvIndependent (ti : TypeInfo) (fuel : Nat) (S : Ty) : Prop :=
  ∀ envTy, completionSignaturesOf ti fuel S [default] = completionSignaturesOf ti fuel S [envTy]

/-- [exec.adapt.general]/3: an adaptor whose children are all
non-dependent is itself non-dependent. -/
theorem parentSigs_envIndependent (ti : TypeInfo) (fuel : Nat) (a : AdaptorImpl)
    (children : List Ty) (h : ∀ c ∈ children, EnvIndependent ti fuel c) (envTy : Ty) :
    parentSigs ti fuel a children (default : Ty) = parentSigs ti fuel a children envTy := by
  unfold parentSigs
  rw [List.map_congr_left]
  intro c hc
  rw [h c hc envTy]

/-- [exec.adapt.general]/3: when a parent sender is connected to a receiver
`rcvr`, any receiver used to connect a child sender has an associated
environment equal to `FWD-ENV(get_env(rcvr))`. -/
def childReceiverEnv (rcvrEnv : Env) : Env := fwdEnv rcvrEnv

theorem childReceiverEnv_query (rcvrEnv : Env) (q : Query) :
    (childReceiverEnv rcvrEnv).query q = (fwdEnv rcvrEnv).query q := rfl

theorem childReceiverEnv_forwards (rcvrEnv : Env) (q : Query) (h : forwardingQuery q) :
    (childReceiverEnv rcvrEnv).query q = rcvrEnv.query q := fwdEnv_forwards rcvrEnv q h

/-- [exec.adapt.general]/4: an adaptor specified to include
`set_error_t(exception_ptr)` may omit it when the implementation never
potentially evaluates an error completion with an `exception_ptr`. -/
def omitExceptionPtrErrorSig (emitsExnPtrError : Bool) (sigs : List Sig) : List Sig :=
  if emitsExnPtrError then sigs else sigs.filter (· ≠ (.setError, [.exceptionPtr]))

theorem omitExceptionPtrErrorSig_emits {sigs : List Sig} (h : emitsExnPtrError = true) :
    omitExceptionPtrErrorSig emitsExnPtrError sigs = sigs := by simp [omitExceptionPtrErrorSig, h]

theorem omitExceptionPtrErrorSig_notMem {sigs : List Sig} (h : emitsExnPtrError = false) :
    (.setError, [.exceptionPtr]) ∉ omitExceptionPtrErrorSig emitsExnPtrError sigs := by
  simp [omitExceptionPtrErrorSig, h]

theorem omitExceptionPtrErrorSig_preserves {sigs : List Sig} (h : emitsExnPtrError = false)
    {s : Sig} (hs : s ≠ (.setError, [.exceptionPtr])) : s ∈ sigs →
    s ∈ omitExceptionPtrErrorSig emitsExnPtrError sigs := by
  simp only [omitExceptionPtrErrorSig, h]
  exact fun hm => (List.mem_filter).mpr ⟨hm, by simp [hs]⟩

/-! ## [exec.adapt.obj] Closure objects -/

/-- A pipeable sender adaptor closure object ([exec.adapt.obj]/1–3), as a
function object: what `c(sndr)` produces and the facts of /2 and /3. -/
structure Closure where
  /-- The type of `c(sndr)`; `none` when the call is ill-formed. -/
  apply : Ty → Option Ty
  /-- Whether the initializations of the closure's state entities
  ([func.def]) are well-formed. -/
  initWF : Bool
  /-- `T` models `derived_from<sender_adaptor_closure<T>>`. -/
  derivedFromClosureBase : Bool
  /-- `T` has no other base classes of type `sender_adaptor_closure<U>`
  for any other type `U`. -/
  noOtherClosureBase : Bool
  /-- `T` does not satisfy `sender`. -/
  notSender : Bool
  /-- Whether the type `D` of the operand is complete ([exec.adapt.obj]/3). -/
  complete : Bool
  /-- Whether overload resolution selects a program-defined `operator|`
  for an expression involving an object of type `cv D` ([exec.adapt.obj]/3). -/
  programDefinedPipe : Bool
  deriving Inhabited

/-- [exec.adapt.obj]/2: `t` is a pipeable sender adaptor closure object. -/
def isPipeableClosure (c : Closure) : Bool :=
  c.derivedFromClosureBase && c.noOtherClosureBase && c.notSender

/-- [exec.adapt.general]/2, [exec.adapt.obj]/1: `sndr | c` is `c(sndr)`. -/
def pipe (c : Closure) (sndr : Ty) : Option Ty := c.apply sndr

theorem pipe_eq_apply (c : Closure) (sndr : Ty) : pipe c sndr = c.apply sndr := rfl

/-- [exec.adapt.obj]/1: `c | d` produces a pipeable sender adaptor closure
object `e`, a perfect forwarding call wrapper whose target object is `d`
and whose single bound argument is `c`, with call pattern `d2(c2(arg))`. -/
def Closure.compose (c d : Closure) : Closure :=
  { apply := fun s => (c.apply s).bind d.apply
    initWF := c.initWF && d.initWF
    derivedFromClosureBase := true
    noOtherClosureBase := true
    notSender := true
    complete := true
    programDefinedPipe := false }

theorem Closure.compose_apply (c d : Closure) (s : Ty) :
    (c.compose d).apply s = (c.apply s).bind d.apply := rfl

/-- [exec.adapt.obj]/1: `c | d` is well-formed if and only if the
initializations of the state entities of `e` are all well-formed. -/
theorem Closure.compose_initWF_iff (c d : Closure) : (c.compose d).initWF = true ↔ c.initWF ∧ d.initWF := by
  simp [Closure.compose]

theorem Closure.compose_isPipeable (c d : Closure) : isPipeableClosure (c.compose d) = true := by
  simp [isPipeableClosure, Closure.compose]

/-- [exec.adapt.obj]/3: before an operand of type `cv D` is used with `|`,
`D` shall be complete and model `derived_from<sender_adaptor_closure<D>>`. -/
def pipeOperandRequirement (c : Closure) : Requirement :=
  ⟨c.complete = true ∧ c.derivedFromClosureBase = true, .illFormed⟩

/-- [exec.adapt.obj]/3: the behavior of `d | c` is undefined if overload
resolution selects a program-defined `operator|`. -/
def pipeOperandBehavior (c : Closure) : BehaviorClass :=
  if c.programDefinedPipe then .undefined else .defined

theorem pipeOperandBehavior_programDefined (c : Closure) (h : c.programDefinedPipe = true) :
    pipeOperandBehavior c = .undefined := by simp [pipeOperandBehavior, h]

theorem pipeOperandBehavior_library (c : Closure) (h : c.programDefinedPipe = false) :
    pipeOperandBehavior c = .defined := by simp [pipeOperandBehavior, h]

/-- [exec.adapt.obj]/4: a pipeable sender adaptor object: a customization
point object accepting a sender first and returning a sender. -/
structure PipeableAdaptor where
  /-- The types of the arguments after the sender. -/
  extraArgTypes : List Ty
  /-- The type of `adaptor(sndr, args...)`; `none` when ill-formed. -/
  apply : Ty → List Ty → Option Ty
  /-- Whether the initializations of the bound argument entities of
  `adaptor(args...)` ([exec.adapt.obj]/5) are well-formed. -/
  boundArgsInitWF : Bool
  deriving Inhabited

/-- An adaptor accepting only a sender is a pipeable sender adaptor
closure object ([exec.adapt.obj]/4). -/
def PipeableAdaptor.toClosure (p : PipeableAdaptor) : Closure :=
  { apply := fun s => p.apply s p.extraArgTypes
    initWF := p.boundArgsInitWF
    derivedFromClosureBase := true
    noOtherClosureBase := true
    notSender := true
    complete := true
    programDefinedPipe := false }

/-- [exec.adapt.obj]/5: `adaptor(args...)` produces a closure `f` with call
pattern `adaptor(rcvr, bound_args...)`. -/
def PipeableAdaptor.boundClosure (p : PipeableAdaptor) : Closure := p.toClosure

theorem PipeableAdaptor.boundClosure_callPattern (p : PipeableAdaptor) (s : Ty) :
    (p.boundClosure).apply s = p.apply s p.extraArgTypes := rfl

/-- [exec.adapt.obj]/5: `adaptor(args...)` is well-formed if and only if the
initializations of the bound argument entities are all well-formed. -/
theorem PipeableAdaptor.boundClosure_wf_iff (p : PipeableAdaptor) :
    (p.boundClosure).initWF = true ↔ p.boundArgsInitWF = true := Iff.rfl

/-- [exec.adapt.obj]/4: an adaptor that accepts only one argument is a
pipeable sender adaptor closure object. -/
theorem PipeableAdaptor.oneArg_isPipeable (p : PipeableAdaptor) :
    isPipeableClosure p.toClosure = true := by simp [isPipeableClosure, PipeableAdaptor.toClosure]

/-! ## [exec.write.env] `execution::write_env` -/

def writeEnvTag : Ty := tagTy ids.writeEnv

/-- [exec.write.env]/2: `write_env(sndr, env)` is ill-formed unless
`decltype((sndr))` satisfies `sender` and `decltype((env))` satisfies
`queryable`. -/
def writeEnvWellFormed (ti : TypeInfo) (sndr envTy : Ty) : Bool :=
  sender ti sndr && ti.queryable envTy

/-- [exec.write.env]/2: otherwise it is expression-equivalent to
`make-sender(write_env, env, sndr)`. -/
def writeEnvExpr (sndr envTy : Ty) : Ty := makeSenderTy writeEnvTag envTy [sndr]

/-- [exec.write.env]/3–4: `join-env(state, env)` returns a queryable object
whose `query(q)` is `state.query(q)` when valid, otherwise `env.query(q)`
— the `JOIN-ENV` of [exec.snd.expos]/6. -/
def writeEnvJoinEnv (state env : Env) : Env := joinEnv state env

theorem writeEnvJoinEnv_state (state env : Env) (q : Query) (v : QueryVal)
    (h : state.query q = some v) : (writeEnvJoinEnv state env).query q = some v :=
  joinEnv_left state env q v h

theorem writeEnvJoinEnv_env (state env : Env) (q : Query) (v : QueryVal)
    (h : state.query q = none) (he : env.query q = some v) :
    (writeEnvJoinEnv state env).query q = some v := by
  rw [writeEnvJoinEnv]; exact joinEnv_right state env q v h he

/-- [exec.write.env]/3: the environment of the receiver the adapted sender
is connected with: `join-env(state, FWD-ENV(get_env(rcvr)))`. -/
def writeEnvChildEnv (state rcvrEnv : Env) : Env :=
  writeEnvJoinEnv state (fwdEnv rcvrEnv)

/-- [exec.write.env]/5: `check-types<Sndr, Env...>` is
`get_completion_signatures<child-type<Sndr>, JoinEnv...>()`, where `JoinEnv`
is the type of `join-env(declval<State>(), FWD-ENV(declval<Env>()))`. -/
def writeEnvJoinEnvTy (ti : TypeInfo) (Sndr envTy : Ty) : Ty :=
  .tpl ids.joinEnv (.ofList [(ti.dataType Sndr).getD .void, envTy])

/-- [exec.write.env]/5: the completion signatures of the adapted sender in
the joined environment. -/
def writeEnvCheckTypes (ti : TypeInfo) (fuel : Nat) (Sndr envTy : Ty) : Option ComplSigsOutcome :=
  (ti.childType Sndr 0).bind (fun c =>
    getCompletionSignatures ti fuel c [writeEnvJoinEnvTy ti Sndr envTy])

/-! ## [exec.unstoppable] `execution::unstoppable` -/

/-- The type of `never_stop_token{}`. -/
def neverStopTokenTy : Ty := tagTy ids.neverStopToken

/-- The type of the query object `get_stop_token_t`. -/
def getStopTokenTy : Ty := .queryObject 0

/-- The type of `prop(get_stop_token, never_stop_token{})`: a queryable
object answering `get_stop_token` with a `never_stop_token`. -/
def neverStopPropTy : Ty := .tpl ids.prop (.ofList [getStopTokenTy, neverStopTokenTy])

/-- The environment of `prop(get_stop_token, never_stop_token{})`. -/
def neverStopEnv : Env := makeEnv .getStopToken (.stopToken false)

theorem neverStopEnv_stopToken : neverStopEnv.query .getStopToken = some (.stopToken false) :=
  makeEnv_query .getStopToken (.stopToken false)

/-- [exec.unstoppable]/2: `unstoppable(sndr)` is expression-equivalent to
`write_env(sndr, prop(get_stop_token, never_stop_token{}))`. -/
def unstoppableExpr (sndr : Ty) : Ty := writeEnvExpr sndr neverStopPropTy

theorem unstoppableExpr_eq (sndr : Ty) :
    unstoppableExpr sndr = writeEnvExpr sndr neverStopPropTy := rfl

/-- [exec.unstoppable]/1: the inner sender is connected with a receiver
whose environment is the outer receiver's, except that `get_stop_token`
yields a `never_stop_token`. -/
def unstoppableChildEnv (rcvrEnv : Env) : Env := writeEnvChildEnv neverStopEnv rcvrEnv

theorem unstoppableChildEnv_stopToken (rcvrEnv : Env) :
    (unstoppableChildEnv rcvrEnv).query .getStopToken = some (.stopToken false) :=
  writeEnvJoinEnv_state neverStopEnv (fwdEnv rcvrEnv) .getStopToken _ (neverStopEnv_stopToken)

theorem unstoppableChildEnv_forwards (rcvrEnv : Env) (q : Query) (hq : q ≠ .getStopToken)
    (hf : forwardingQuery q) : (unstoppableChildEnv rcvrEnv).query q = rcvrEnv.query q := by
  simp [unstoppableChildEnv, writeEnvChildEnv, writeEnvJoinEnv, joinEnv, fwdEnv_forwards rcvrEnv q hf,
    neverStopEnv, makeEnv, hq]

end CppStd.Exec.Part02
