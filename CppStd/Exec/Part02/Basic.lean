import CppStd.Core

/-!
# Shared vocabulary for [exec.snd.concepts]–[exec.when.all]

The senders-and-receivers clause is phrased almost entirely in terms of
C++ types and constant-expression type computations. This file fixes the
abstract vocabulary that the subclauses of the unit share:

* `Ty`: the fragment of C++ types that the clause manipulates
  ([exec.cmplsig], [exec.general]).
* `Sig`: a completion signature `Tag(Args...)` ([exec.cmplsig]).
* `Env` / `Query` / `QueryVal`: a queryable object as a function from
  query objects to results ([exec.envs], [exec.queries.expos]).
* `TypeInfo`: the type-level facts that the draft defines in subclauses
  outside this unit (`sender_concept`, `queryable`, `invocable`, the
  library-provided sender's member `get_completion_signatures`, ...).
  They are parameters here; every rule of this unit is a definition over
  them.
* `Event`: the observable steps of an asynchronous operation, used to state
  the "shall" rules for the sender adaptors ([exec.async.ops]).
-/

namespace CppStd.Exec.Part02

/-! ## Completion tags and signatures [exec.cmplsig] -/

/-- The three completion tag types `set_value_t`, `set_error_t`,
`set_stopped_t` ([exec.cmplsig], [exec.general]). -/
inductive CompletionTag where
  | setValue | setError | setStopped
  deriving Repr, DecidableEq, Inhabited

/-- Tags used by `transform_sender`: the completion tag being transformed or
the `start` tag ([exec.snd.transform]/2, [exec.snd.general]). -/
inductive TransformTag where
  | setValue | start
  deriving Repr, DecidableEq, Inhabited

/-! ## Types -/

-- Lists of types are the mutual inductive `TyList`, converted to and from
-- `List Ty` with `TyList.toList` / `TyList.ofList`.
mutual
  /-- The types that appear in the clause. `fund` embeds a `CppStd.Fundamental`
  type; the other constructors name library types whose structure the clause
  reasons about. -/
  inductive Ty where
  | void
  | bool
  /-- `std::exception_ptr`. -/
  | exceptionPtr
  /-- `std::monostate`. -/
  | monostate
  /-- The unspecified empty class type `none-such` ([exec.snd.expos]). -/
  | noneSuch
  /-- The type of an `unspecified-exception` object ([exec.snd.general]/8). -/
  | unspecifiedException
  /-- `dependent_sender_error`. -/
  | dependentSenderError
  /-- A fundamental type ([basic.fundamental]). -/
  | fund (f : Fundamental)
  /-- A completion tag type. -/
  | completionTag (t : CompletionTag)
  | rref (t : Ty)
  | lref (t : Ty)
  | cv (c : CV) (t : Ty)
  /-- A function type `R(Args...)`; also a completion signature when `R` is
  a completion tag. -/
  | fn (ret : Ty) (args : TyList)
  /-- `tuple<Ts...>`. -/
  | tuple (xs : TyList)
  /-- `variant<Alts...>`. -/
  | variant (alts : TyList)
  /-- `optional<T>`. -/
  | optional (t : Ty)
  /-- `coroutine_handle<P>`. -/
  | coroutineHandle (promise : Ty)
  /-- `env<>`. -/
  | env
  /-- The exposition-only `env-promise<Env>` ([exec.awaitable]/6). -/
  | envPromise (env : Ty)
  /-- The exposition-only `connect-awaitable-promise` ([exec.connect]/4). -/
  | connectAwaitablePromise
  /-- A query object type such as `get_stop_token_t`; identified by an id. -/
  | queryObject (id : Nat)
  /-- `inplace_stop_source`. -/
  | inplaceStopSource
  /-- `stop_callback_for_t<Token, F>`. -/
  | stopCallback (token : Ty) (fn : Ty)
  /-- A class-type specialization with a name given by `EntityId`, e.g. an
  execution domain `D` or a sender tag type such as `just_t`. -/
  | tpl (name : EntityId) (args : TyList)
  /-- The exposition-only empty class `empty-variant` ([exec.cmplsig]). -/
  | emptyVariant
  /-- A sender's data object ([exec.snd.expos] `product-type`). -/
  | productType (tag : Ty) (data : Ty) (children : TyList)
  deriving Repr, DecidableEq, Inhabited

/-- A list of types. -/
inductive TyList where
  | nil
  | cons (t : Ty) (ts : TyList)
  deriving Repr, DecidableEq, Inhabited
end

namespace TyList
def toList : TyList → List Ty
  | nil => []
  | cons t ts => t :: ts.toList
def ofList : List Ty → TyList
  | [] => .nil
  | t :: ts => .cons t (ofList ts)
theorem toList_ofList (ts : List Ty) : (ofList ts).toList = ts := by
  induction ts <;> simp [ofList, toList, *]
end TyList

instance : BEq Ty := ⟨fun a b => decide (a = b)⟩

@[simp] theorem Ty.beq_eq (a b : Ty) : (a == b) = decide (a = b) := rfl

theorem Ty.beq_iff_eq (a b : Ty) : (a == b) = true ↔ a = b := by simp

/-- A completion signature `Tag(Args...)` ([exec.cmplsig]). -/
abbrev Sig := CompletionTag × List Ty

instance : BEq Sig := ⟨fun a b => decide (a = b)⟩

/-- `Sig` viewed as the function type `Tag(Args...)`. -/
def sigToTy (s : Sig) : Ty := .fn (.completionTag s.1) (.ofList s.2)

/-- The entity id naming `completion_signatures`. -/
def completionSignaturesId : EntityId := ⟨1⟩

/-- The type `completion_signatures<Sigs...>` ([exec.cmplsig]). -/
def completionSignaturesTy (sigs : List Sig) : Ty :=
  .tpl completionSignaturesId (.ofList (sigs.map sigToTy))

/-- Signatures of the type `completion_signatures<Sigs...>`, if `T` is one. -/
def completionSignaturesArgs (T : Ty) : Option (List Sig) :=
  match T with
  | .tpl n args => if n = completionSignaturesId then
      some ((args.toList.filterMap (fun t => match t with
        | .fn (.completionTag tag) args => some (tag, args.toList)
        | _ => none)))
    else none
  | _ => none

/-- The value-signature type `set_value_t(As...)` ([exec.snd.concepts]/5). -/
def valueSignature (args : List Ty) : Ty := .fn (.completionTag .setValue) (.ofList args)

/-- [exec.general]/3: `MATCHING-SIG(F1, F2)` for function types `R1(Args1...)`
and `R2(Args2...)` is `same_as<R1(Args1&&...), R2(Args2&&...)>`. -/
def matchingSig (s₁ s₂ : Sig) : Bool :=
  s₁.1 == s₂.1 && (s₁.2.map Ty.rref) == (s₂.2.map Ty.rref)

/-- `completion_signatures<Sigs...>::count-of(tag)` ([exec.cmplsig]/8): the
number of signatures of the form `Tag(Ts...)`. -/
def countOf (tag : CompletionTag) (sigs : List Sig) : Nat :=
  (sigs.filter (·.1 == tag)).length

/-- `cs.for-each(fn)` invokes `fn` once per signature. -/
def forEach (sigs : List Sig) (fn : Sig → α) : List α := sigs.map fn

/-- Decays a type ([meta.unary.prop]): removes cv-qualifiers and reference,
replaces arrays/functions by pointers (the latter not modelled). -/
def Ty.decay : Ty → Ty
  | .cv _ t => t.decay
  | .rref t | .lref t => t.decay
  | t => t

/-- [basic.type.qualifier]: the unqualified type. -/
def Ty.removeCV : Ty → Ty
  | .cv _ t => t.removeCV
  | t => t

/-- Whether two types are the same ignoring cv-qualifiers ([exec.snd.transform]/2). -/
def sameIgnoringCV (a b : Ty) : Bool := a.removeCV == b.removeCV

/-- `variant-or-empty<Ts...>` ([exec.cmplsig]): `variant<decay_t<Ts>...>` with
duplicates removed, or the empty class `empty-variant` for an empty pack. -/
def variantOrEmpty (ts : List Ty) : Option Ty :=
  match (ts.map Ty.decay).eraseDups with
  | [] => some .emptyVariant
  | us => some (.variant (.ofList us))

/-- `decayed-tuple<Ts...>` ([exec.cmplsig]). -/
def decayedTuple (ts : List Ty) : Ty := .tuple (.ofList (ts.map Ty.decay))

/-- `type_identity_t<Ts...>`; ill-formed unless the pack has one element. -/
def typeIdentity (ts : List Ty) : Option Ty :=
  match ts with | [t] => some t | _ => none

/-- [exec.cmplsig]/2–3: `gather-signatures<Tag, Completions, Tuple, Variant>`
is `Variant<Tuple<Ts₀...>, ...>` over the signatures `Tag(Ts...)` in
`Completions`. `none` when some `Tuple<Ts...>` is ill-formed (e.g.
`type_identity_t` of a pack of length other than one). -/
def mapMO {α β : Type} : List α → (α → Option β) → Option (List β)
  | [], _ => some []
  | t :: ts, f => match f t with
    | some a => match mapMO ts f with
      | some as => some (a :: as)
      | none => none
    | none => none

@[simp] theorem mapMO_length {α β : Type} : ∀ (ts : List α) (f : α → Option β) (as : List β),
    mapMO ts f = some as → as.length = ts.length
  | [], _, _, h => by simp [mapMO] at h; simp [← h]
  | t :: ts, f, as, h => by
    simp only [mapMO] at h
    split at h
    · rename_i a h1
      split at h
      · rename_i as' h2
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.length_cons, mapMO_length ts f as' h2]
      · simp at h
    · simp at h

def gatherSignatures (tag : CompletionTag) (sigs : List Sig)
    (tuple variant : List Ty → Option Ty) : Option Ty :=
  match mapMO ((sigs.filter (·.1 == tag)).map (fun s : Sig => s.2)) tuple with
  | some tuples => variant tuples
  | none => none

/-- `value_types_of_t<Sndr, Env, Tuple, Variant>` ([exec.cmplsig]). -/
def valueTypesOf (cs : List Sig) (tuple variant : List Ty → Option Ty) : Option Ty :=
  gatherSignatures .setValue cs tuple variant

/-- `error_types_of_t<Sndr, Env>` ([exec.cmplsig]). -/
def errorTypesOf (cs : List Sig) (variant : List Ty → Option Ty) : Option Ty :=
  gatherSignatures .setError cs typeIdentity variant

/-- `sends_stopped<Sndr, Env>` ([exec.cmplsig]). -/
def sendsStopped (cs : List Sig) : Bool :=
  (gatherSignatures .setStopped cs typeIdentity (fun _ => some (.tuple .nil))).isSome &&
    cs.any (·.1 == .setStopped)

/-- [exec.snd.concepts]/8: `SET-VALUE-SIG(T)` is `set_value_t()` for
cv `void`, otherwise `set_value_t(T)`. -/
def setValueSigOf (t : Ty) : Sig :=
  (.setValue, if t.removeCV == .void then [] else [t])

theorem setValueSigOf_eq (T : Ty) :
    setValueSigOf T = (.setValue, if sameIgnoringCV T .void = true then [] else [T]) := rfl

theorem setValueSigOf_void : setValueSigOf .void = (.setValue, []) := by simp [setValueSigOf, Ty.removeCV]
theorem setValueSigOf_cv_void (c : CV) : setValueSigOf (.cv c .void) = (.setValue, []) := by simp [setValueSigOf, Ty.removeCV]
theorem setValueSigOf_cv_cv_void (c c' : CV) : setValueSigOf (.cv c (.cv c' .void)) = (.setValue, []) := by
  simp [setValueSigOf, Ty.removeCV]
theorem setValueSigOf_int : setValueSigOf (.fund .int) = (.setValue, [.fund .int]) := by simp [setValueSigOf, Ty.removeCV]

/-! ## Queryable objects [exec.envs], [exec.queries.expos] -/

/-- The query objects this unit needs. -/
inductive Query where
  | getStopToken
  | getDomain
  | getCompletionDomain (t : CompletionTag)
  | getCompletionScheduler (t : CompletionTag)
  | getStartScheduler
  /-- Any other query object; identity is an abstract id. -/
  | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A scheduler `sch` ([exec.sched]): the type its `schedule()` returns and
the domain it reports. -/
structure Scheduler where
  /-- `decltype(sch.schedule())`. -/
  scheduleResult : Ty
  /-- The domain of the execution resource `sch` belongs to. -/
  domain : Ty
  /-- Identity of the scheduler object. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Results of queries. -/
inductive QueryVal where
  /-- A stop token; `true` if a stop can ever be requested. -/
  | stopToken (stoppable : Bool)
  | domain (d : Ty)
  | scheduler (s : Scheduler)
  | other (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A queryable object ([exec.general], `queryable`): a function from query
objects to results; `none` means the query is ill-formed. -/
structure Env where
  query : Query → Option QueryVal
  deriving Inhabited

/-- [exec.snd.expos]/4: `MAKE-ENV(q, v)` answers `q` with `v` and nothing
else. -/
def makeEnv (q : Query) (v : QueryVal) : Env := ⟨fun q' => if q' = q then some v else none⟩

/-- [exec.snd.expos]/6: `JOIN-ENV(env1, env2)` asks `env1` first, then `env2`. -/
def joinEnv (env1 env2 : Env) : Env := ⟨fun q => env1.query q <|> env2.query q⟩

/-- [exec.fwd.env]: whether a query object's type satisfies
`forwarding-query`. Modelled as a property of the query object itself. -/
def forwardingQuery : Query → Bool
  | .getStopToken => true
  | .getDomain => true
  | .getCompletionDomain _ => true
  | .getCompletionScheduler _ => true
  | .getStartScheduler => true
  | .other _ => false

/-- [exec.snd.expos]/3: `FWD-ENV(env)` answers only forwarding queries. -/
def fwdEnv (env : Env) : Env :=
  ⟨fun q => if forwardingQuery q then env.query q else none⟩

/-- [exec.snd.expos]/9: `SCHED-ENV(sch)` answers `get_start_scheduler` with
`sch` and `get_domain` as `sch` does. -/
def schedEnv (sch : Scheduler) : Env :=
  ⟨fun q =>
    match q with
    | .getStartScheduler => some (.scheduler sch)
    | .getDomain => some (.domain sch.domain)
    | _ => none⟩

theorem joinEnv_left (env1 env2 : Env) (q : Query) (v : QueryVal)
    (h : env1.query q = some v) : (joinEnv env1 env2).query q = some v := by
  simp [joinEnv, h]

theorem joinEnv_right (env1 env2 : Env) (q : Query) (v : QueryVal)
    (h₁ : env1.query q = none) (h₂ : env2.query q = some v) :
    (joinEnv env1 env2).query q = some v := by
  simp [joinEnv, h₁, h₂]

theorem joinEnv_none (env1 env2 : Env) (q : Query)
    (h₁ : env1.query q = none) (h₂ : env2.query q = none) :
    (joinEnv env1 env2).query q = none := by
  simp [joinEnv, h₁, h₂]

theorem fwdEnv_forwards (env : Env) (q : Query) (h : forwardingQuery q) :
    (fwdEnv env).query q = env.query q := by simp [fwdEnv, h]

theorem fwdEnv_hides (env : Env) (q : Query) (h : ¬ forwardingQuery q) :
    (fwdEnv env).query q = none := by simp [fwdEnv, h]

theorem makeEnv_query (q : Query) (v : QueryVal) : (makeEnv q v).query q = some v := by
  simp [makeEnv]

/-- The queries answered by an environment. -/
def Env.answers (e : Env) : List Query :=
  [.getStopToken, .getDomain, .getCompletionDomain .setValue, .getCompletionDomain .setError,
    .getCompletionDomain .setStopped, .getCompletionScheduler .setValue,
    .getCompletionScheduler .setError, .getCompletionScheduler .setStopped,
    .getStartScheduler].filter (fun q => (e.query q).isSome)

/-! ## Type-level parameters -/

/-- The facts about the operand of a `co_await` that [expr.await] supplies:
`GET-AWAITER(c, p)` ([expr.await]/3) and the awaiter's members. -/
structure AwaiterInfo where
  /-- `decltype(GET-AWAITER(c, p...))` for an operand of type `C` in a
  context whose promises have the given types; `none` when ill-formed. -/
  getAwaiter : Ty → List Ty → Option Ty
  /-- `a.await_ready()` is well-formed and contextually convertible to `bool`. -/
  awaitReady : Ty → Bool
  /-- `decltype(a.await_suspend(h))`; `none` when ill-formed. -/
  awaitSuspendResult : Ty → Option Ty
  /-- `decltype(a.await_resume())`; `none` when ill-formed. -/
  awaitResume : Ty → Option Ty

/-- Facts about C++ types that the draft defines in subclauses outside this
unit. Each field names its owning subclause. Rules of this unit are
definitions over a `TypeInfo`. -/
structure TypeInfo where
  /-- `derived_from<typename remove_cvref_t<T>::sender_concept, sender_tag>`
  ([exec.snd.concepts]/1). -/
  hasSenderTag : Ty → Bool
  /-- `derived_from<typename remove_cvref_t<T>::receiver_concept, receiver_tag>`
  ([exec.recv.concepts]/1). -/
  hasReceiverTag : Ty → Bool
  /-- `callable<Tag, remove_cvref_t<Rcvr>, Args...>` ([exec.general]): the
  completion function is invocable with the receiver and the argument types. -/
  callable : CompletionTag → Ty → List Ty → Bool
  /-- `queryable<T>` ([exec.general]/1): `destructible<T>` and `T::query`
  well-formed. -/
  queryable : Ty → Bool
  /-- `{ get_env(declval<const T&>()) } -> queryable` is well-formed. -/
  getEnvQueryable : Ty → Bool
  /-- `env_of_t<Rcvr>`: the type of `get_env(rcvr)`. -/
  envOf : Ty → Ty
  /-- `move_constructible<T>`. -/
  moveConstructible : Ty → Bool
  /-- `is_nothrow_move_constructible_v<T>`. -/
  nothrowMoveConstructible : Ty → Bool
  /-- `constructible_from<T, Args...>`. -/
  constructibleFrom : Ty → List Ty → Bool
  /-- `copy_constructible<T>`. -/
  copyConstructible : Ty → Bool
  /-- `invocable<F, Args...>`. -/
  invocable : Ty → List Ty → Bool
  /-- `is_nothrow_invocable_v<F, Args...>`. -/
  nothrowInvocable : Ty → List Ty → Bool
  /-- `invoke_result_t<F, Args...>`; `none` when ill-formed. -/
  invokeResult : Ty → List Ty → Option Ty
  /-- The facts about `co_await` operands that [expr.await] defines; the
  concepts `is-awaiter` and `is-awaitable` are defined over it in
  `Awaitable.lean` ([exec.awaitable]/3). -/
  awaiters : AwaiterInfo
  /-- Whether a sender type exposes a member `connect` accepting an rvalue
  sender and the receiver type; `none` when ill-formed, else the
  operation-state type ([exec.connect]/6). -/
  connectRvalueWF : Ty → Ty → Option Ty
  /-- Same for an lvalue sender ([exec.snd.concepts]/9). -/
  connectLvalueWF : Ty → Ty → Option Ty
  /-- Whether `auto&& [tag, data, ...children] = sndr` is well-formed for a
  non-library tuple-like sender type via the tuple-like protocol
  ([dcl.struct.bind]); `some` the type of `tag`. -/
  tupleLikeTag : Ty → Option Ty
  /-- The type of the member call
  `Sndr::template get_completion_signatures<Sndr, Env...>()` of a
  library-provided sender ([exec.snd.expos]); `none` when ill-formed. -/
  memberGetComplSigs : Ty → List Ty → Option Ty
  /-- The decayed type of `get_domain(env)` for an environment type; `none`
  when the expression is ill-formed ([exec.snd.transform]/1). -/
  getDomain : Ty → Option Ty
  /-- The decayed type of `get_completion_domain<>(get_env(s), env)` for a
  sender type and an environment type; `none` when ill-formed
  ([exec.snd.transform]/1). -/
  getCompletionDomain : Ty → Ty → Option Ty
  /-- `decay_t<decltype(get_env(s))>` for the sender type ([exec.snd.transform]/1). -/
  senderEnvOf : Ty → Ty
  /-- Well-formedness of `tag().transform_sender(Tag(), sndr, env)` where
  `tag` is a sender's tag type ([exec.domain.default]/1): the result type and
  whether the expression is `noexcept`. -/
  tagTransformSenderWF : Ty → TransformTag → Ty → Ty → Option (Ty × Bool)
  /-- Well-formedness of `D().transform_sender(tag, s, env)` for a domain
  type `D` that is neither `default_domain` nor a specialization of
  `indeterminate_domain` (whose behaviour the draft defines); result type
  and `noexcept` ([exec.domain.indeterminate]/2, [exec.snd.transform]/2). -/
  userTransformSenderWF : Ty → TransformTag → Ty → Ty → Option (Ty × Bool)
  /-- Well-formedness of `Tag().apply_sender(sndr, args...)`
  ([exec.domain.default]/4). -/
  tagApplySenderWF : Ty → Ty → List Ty → Option (Ty × Bool)
  /-- Well-formedness of `dom.apply_sender(...)` for a domain type other
  than `default_domain` ([exec.snd.apply]/1). -/
  userApplySenderWF : Ty → Ty → Ty → List Ty → Option (Ty × Bool)
  /-- The type of `static_cast<Sndr>(sndr)`: the decayed type of `Sndr`. -/
  decayTy : Ty → Ty
  /-- `operation_state<T>` ([exec.async.ops]). -/
  isOperationState : Ty → Bool
  /-- Whether `T` models `scheduler` ([exec.sched]). -/
  isScheduler : Ty → Bool
  /-- `schedule_result_t<Sch>` ([exec.sched]). -/
  scheduleResult : Ty → Option Ty
  /-- `connect_result_t<Sndr, Rcvr>`; `none` when ill-formed. -/
  connectResult : Ty → Ty → Option Ty
  /-- `data-type<Sndr>` ([exec.snd.expos]): `decltype(s.template get<1>())`. -/
  dataType : Ty → Option Ty
  /-- `child-type<Sndr, I>` ([exec.snd.expos]): `decltype(s.template get<I+2>())`. -/
  childType : Ty → Nat → Option Ty
  /-- `indices-for<Sndr>` ([exec.snd.expos]): the number of children. -/
  numChildren : Ty → Nat
  /-- Whether `T` satisfies `movable-value` ([exec.general]/2). -/
  movableValue : Ty → Bool
  /-- Whether `T` is a pipeable sender adaptor closure object
  ([exec.adapt.obj]/2). -/
  isClosure : Ty → Bool
  /-- Whether `is_execution_policy_v<T>` ([exec.policy.general]). -/
  isExecutionPolicy : Ty → Bool
  /-- `decayed-typeof<CSO>(decltype(args)...)`: the signature
  `CSO(Args...)` seen as a completion signature. -/
  decayedTypeOf : CompletionTag → List Ty → Sig
  /-- Whether `T` models `integral` ([concepts.arithmetic]). -/
  isIntegral : Ty → Bool

namespace TypeInfo

/-- `receiver<T>` ([exec.recv.concepts]/1). -/
def receiver (ti : TypeInfo) (R : Ty) : Bool :=
  ti.hasReceiverTag R && ti.getEnvQueryable R && ti.moveConstructible R &&
    ti.constructibleFrom R [R] && ti.nothrowMoveConstructible R

/-- `valid-completion-for<Sig, Rcvr>` ([exec.recv.concepts]/1): the tag is
callable with the receiver and the signature's argument types. -/
def validCompletionFor (ti : TypeInfo) (R : Ty) (s : Sig) : Bool :=
  ti.callable s.1 R s.2

/-- `receiver-of<Rcvr, Completions>`: every signature of the set is a valid
completion for the receiver ([exec.recv.concepts]/1). -/
def receiverOf (ti : TypeInfo) (R : Ty) (sigs : List Sig) : Bool :=
  ti.receiver R && sigs.all (ti.validCompletionFor R)

/-- `sender<T>` ([exec.snd.concepts]/1), see `SenderConcepts.lean` for the
`enable_sender` part; the syntactic part is here. -/
def senderSyntax (ti : TypeInfo) (S : Ty) : Bool :=
  ti.hasSenderTag S && ti.getEnvQueryable S && ti.moveConstructible S &&
    ti.constructibleFrom S [S]

end TypeInfo

/-- The result of `get_completion_signatures<Sndr, Env...>()`
([exec.getcomplsigs]/3): a set of signatures, the `dependent_sender_error`
exception, or an unspecified exception (a type error). -/
inductive ComplSigsOutcome where
  | sigs (cs : List Sig)
  | throwsDependent
  | throwsUnspecified
  deriving Repr, DecidableEq, Inhabited

/-! ## Asynchronous operations [exec.async.ops] -/

/-- An exception carried by an `exception_ptr`, as far as this unit needs
to distinguish them. -/
inductive Exn where
  /-- An exception thrown by a user-supplied function. -/
  | thrown (id : Nat)
  /-- `bad_alloc`. -/
  | badAlloc
  /-- An exception derived from `runtime_error`. -/
  | runtimeError
  deriving Repr, DecidableEq, Inhabited

/-- Result datums passed to completion operations and to user callables. -/
inductive Val where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | exn (e : Exn)
  /-- An index of type `Shape` ([exec.bulk]). -/
  | index (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Identifies an execution agent / resource ([exec.async.ops]). -/
inductive Agent where
  /-- The agent on which `start` was called. -/
  | current
  /-- An agent belonging to a scheduler's associated resource. -/
  | of (sch : Nat)
  /-- An unspecified agent. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- Observable steps of an asynchronous operation ([exec.async.ops]). -/
inductive Event where
  /-- A completion operation on the outer receiver. -/
  | completion (tag : CompletionTag) (args : List Val)
  /-- Invokes the user-supplied callable with the given datums. -/
  | invoke (args : List Val)
  /-- Starts a child sender on an agent. -/
  | startOn (child : Nat) (agent : Agent)
  /-- Transfers execution to an agent. -/
  | transfer (agent : Agent)
  /-- Requests stop on the operation's stop source. -/
  | requestStop
  /-- Invokes the user callable for each index of a range `[begin, end)`. -/
  | invokeRange (begin_ end_ : Nat) (args : List Val)
  deriving Repr, DecidableEq, Inhabited

/-- An asynchronous operation: the set of traces it may produce when
started ([exec.snd.general]/1: "necessarily results in the potential
evaluation of a set of completion operations"). A trace ends with the
completion operation(s) it evaluates. -/
abbrev Trace := List Event

/-- The completion operations potentially evaluated by a trace. -/
def Trace.completions (t : Trace) : List (CompletionTag × List Val) :=
  t.filterMap (fun e => match e with | .completion tag args => some (tag, args) | _ => none)

/-- The completions of an asynchronous operation: those of all its traces. -/
def completionsOf (op : List Trace) : List (CompletionTag × List Val) :=
  op.flatMap Trace.completions

end CppStd.Exec.Part02
