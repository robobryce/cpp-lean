import CppStd.Exec.Part01.Recv

/-!
# [exec.snd] Senders: general ([exec.snd.general]) and exposition-only entities ([exec.snd.expos])
-/

namespace CppStd.Exec.Part01

/-! ## General ([exec.snd.general]) -/

/-- [exec.snd.general]/1: for a sender `sndr` produced by a customizable algorithm with a
default implementation and a receiver `rcvr` such that `sender-to<Sndr, Rcvr>`, connecting
`sndr` to `rcvr` and starting the resulting operation state results in the potential
evaluation of a set of completion operations whose first argument is equal to `rcvr`. -/
def CompletionOperationsOnReceiver (sndr : Sender) (rcvr : Receiver) : Prop :=
  (sndr.connect rcvr).rcvr = rcvr

/-- Connecting a sender that stores the receiver in its operation state makes every
completion operation apply to a receiver equal to `rcvr`. -/
theorem completionOperationsOnReceiver_of_storeRcvr (sndr : Sender) (rcvr : Receiver)
    (h : sndr.connect = fun r => { rcvr := r }) : CompletionOperationsOnReceiver sndr rcvr := by
  unfold CompletionOperationsOnReceiver
  rw [h]

/-- Every potentially evaluated completion operation of `op` has a signature in `cs`. -/
def CompletionSignatures.Covers (cs : CompletionSignatures) (op : OperationState) : Prop :=
  ∀ t : CompletionTag, op.completionSchedulers t.disposition ≠ [] → ∃ sig ∈ cs.sigs, sig.tag = t

/-- [exec.snd.general]/2: `get_completion_signatures<Sndr, Env>()` is a `completion_signatures`
specialization whose arguments are the signatures of the completion operations; if no
signature depends on `Env`, `get_completion_signatures<Sndr>()` is well-formed with the same type. -/
structure CompletionSignaturesOf (sndr : Sender) (env : Env) : Prop where
  /-- every potentially evaluated completion operation has a signature in the signatures -/
  covers : (sndr.signaturesIn env).Covers (sndr.connect default)
  /-- if none of the signatures depend on `Env`, the environment-less query gives the same type -/
  nonDependent : sndr.NonDependent → sndr.sigs env = sndr.sigs Env.empty

/-- [exec.snd.general]/3: for a completion tag `T`, `get_completion_domain<T>(get_env(sndr), env)`
is ill-formed if no completion with tag `T` is potentially evaluated, and otherwise is
`COMMON-DOMAIN<Ds_T...>`, the common domain of the agents that could evaluate a `T` completion. -/
def CompletionDomainOf (sndr : Sender) (env : Env) (t : CompletionTag) (commonDomain : List DomainTag → DomainTag) :
    Prop :=
  (sndr.signaturesIn env).countOf t = 0 ∧
      getCompletionDomain (some t) (Res.pure (Value.other sndr.attrs.ty)) [] = Res.illFormed ∨
    ((sndr.signaturesIn env).countOf t > 0 ∧
      ∃ d : DomainTag,
        getCompletionDomain (some t) (Res.pure (Value.other sndr.attrs.ty)) [] = Res.pure d ∧
          d = commonDomain (List.map (fun s => s.domain) ((sndr.connect default).completionSchedulers t.disposition)))

/-- [exec.snd.expos]/8: the common domain of a pack of domain tags: the common type of the
pack if well-formed, otherwise `indeterminate_domain<Ds...>` with duplicates removed. -/
def commonDomainOf (wellFormed : List DomainTag → Bool) (dedup : List DomainTag → List Ty)
    (ds : List DomainTag) : DomainTag :=
  if wellFormed ds then ds.headD .defaultDomain else .indeterminate (dedup ds)

/-- `COMMON-DOMAIN` of an ill-formed pack is `indeterminate_domain<Ds...>`. -/
theorem commonDomainOf_illFormed (wellFormed : List DomainTag → Bool) (dedup : List DomainTag → List Ty)
    (ds : List DomainTag) (h : wellFormed ds = false) :
    commonDomainOf wellFormed dedup ds = .indeterminate (dedup ds) := by
  simp only [commonDomainOf, h, Bool.false_eq_true, ite_false]

/-- `COMMON-DOMAIN` of a well-formed pack is the common type of the pack. -/
theorem commonDomainOf_wellFormed (wellFormed : List DomainTag → Bool) (dedup : List DomainTag → List Ty)
    (ds : List DomainTag) (h : wellFormed ds = true) :
    commonDomainOf wellFormed dedup ds = ds.headD .defaultDomain := by
  simp only [commonDomainOf, h, ite_true]

/-- [exec.snd.general]/4: each completion operation may be evaluated on one of several
execution agents, as determined by the algorithm, the receiver's environment and child
completions; the operation state records them per disposition. -/
def CompletionAgents (op : OperationState) : Disposition → List Scheduler := op.completionSchedulers

/-- [exec.snd.general]/5, [exec.snd.expos]/1: `sndr.affine()` on a library sender type: unspecified whether
well-formed; if well-formed it meets the requirements of `affine`. -/
def AffineUnspecified (sndr : Sender) (affine : Sender → Res Sender) (meetsAffine : Sender → Prop) : Prop :=
  (affine sndr).wellFormed = true → ∃ s, affine sndr = Res.pure s ∧ meetsAffine s

/-- [exec.snd.general]/6, [exec.snd.expos]/2: `sndr.as_awaitable(p)`: unspecified whether well-formed; if
well-formed it meets the requirements of `as_awaitable`. -/
def AsAwaitableUnspecified (sndr : Sender) (asAwaitable : Sender → Res Value) (meetsAsAwaitable : Value → Prop) : Prop :=
  (asAwaitable sndr).wellFormed = true → ∃ v, asAwaitable sndr = Res.pure v ∧ meetsAsAwaitable v

/-! ## Exposition-only entities ([exec.snd.expos]/4–/10) -/

/-- [exec.snd.expos]/4: `FWD-ENV(env)` is a queryable object answering a query `q` iff
`forwarding_query(q)`; then it answers as `env`. -/
def fwdEnv (forwarding : QueryTag → Bool) (env : Env) : Env :=
  { env with
    query := fun tag args => if forwarding tag then env.query tag args else Res.illFormed
    queryConst := fun tag args => if forwarding tag then env.queryConst tag args else Res.illFormed }

theorem fwdEnv_of_forwarding (forwarding : QueryTag → Bool) (env : Env) {tag : QueryTag}
    (h : forwarding tag = true) : (fwdEnv forwarding env).query tag = env.query tag := by
  simp only [fwdEnv, h, ite_true]

theorem fwdEnv_of_notForwarding (forwarding : QueryTag → Bool) (env : Env) {tag : QueryTag}
    (h : forwarding tag = false) : (fwdEnv forwarding env).query tag = fun _ => Res.illFormed := by
  simp only [fwdEnv, h, Bool.false_eq_true, ite_false]

/-- [exec.snd.expos]/5: `MAKE-ENV(q, v)` is a queryable object whose answer to `q` equals `v`. -/
def makeEnv (q : QueryTag) (v : Value) : Env :=
  { Env.empty with
    query := fun tag _ => if tag = q then Res.pure v else Res.illFormed
    queryConst := fun tag _ => if tag = q then Res.pure v else Res.illFormed }

theorem makeEnv_query (q : QueryTag) (v : Value) (args : List Value) : (makeEnv q v).query q args = Res.pure v := by
  simp only [makeEnv]
  simp

theorem makeEnv_query_other (q q' : QueryTag) (v : Value) (args : List Value) (h : q' ≠ q) :
    (makeEnv q v).query q' args = Res.illFormed := by
  simp only [makeEnv]
  simp [h]

/-- [exec.snd.expos]/6: `JOIN-ENV(env1, env2)` answers with `env1` if well-formed, otherwise
with `env2`, otherwise is ill-formed. -/
def joinEnv (env1 env2 : Env) : Env :=
  { env1 with
    query := fun tag args => (env1.query tag args).orElse (env2.query tag args)
    queryConst := fun tag args => (env1.queryConst tag args).orElse (env2.queryConst tag args) }

theorem joinEnv_of_wellFormed (env1 env2 : Env) (tag : QueryTag) (args : List Value)
    (h : (env1.query tag args).wellFormed = true) : (joinEnv env1 env2).query tag args = env1.query tag args :=
  Res.orElse_wellFormed _ _ h

theorem joinEnv_of_illFormed (env1 env2 : Env) (tag : QueryTag) (args : List Value)
    (h : env1.query tag args = Res.illFormed) : (joinEnv env1 env2).query tag args = env2.query tag args := by
  simp only [joinEnv, h, Res.orElse, Res.illFormed]
  rfl

/-- [exec.snd.expos]/7: the results of `FWD-ENV`, `MAKE-ENV` and `JOIN-ENV` can be
context-dependent: in different contexts the same arguments may yield objects of different
types. A context-dependent result is modelled as a family over contexts. -/
def ContextDependent {α : Type} (_f : α → Res Env) (ctx : Type) (atCtx : ctx → α → Res Env) : Prop :=
  ∃ (c₁ c₂ : ctx) (a : α) (e₁ e₂ : Env), atCtx c₁ a = Res.pure e₁ ∧ atCtx c₂ a = Res.pure e₂ ∧ e₁.ty ≠ e₂.ty

/-- [exec.snd.expos]/9: `COMPL-DOMAIN(Tag, sndr, envs...)` is
`get_completion_domain<Tag>(get_env(sndr), envs...)` if well-formed, otherwise the
common domain of the children's domains. -/
def complDomain (sndr : Sender) (envs : List Env) (t : CompletionTag) (children : List Sender) : Res DomainTag :=
  (getCompletionDomain (some t) (Res.pure (Value.other sndr.attrs.ty)) envs).orElse
    (Res.pure (commonDomainOf (fun _ => false) (fun ds => ds.map (fun _ => .entity 0))
      (children.map (fun c => (getCompletionDomain (some t) (Res.pure (Value.other c.attrs.ty)) envs).value?.getD .defaultDomain))))

/-- [exec.snd.expos]/10: `SCHED-ENV(sch)` is `MAKE-ENV(get_completion_scheduler<set_value_t>(), sch)`. -/
def schedEnv (sch : Scheduler) : Env := makeEnv (.getCompletionScheduler .setValue) (Value.scheduler sch)

theorem schedEnv_query (sch : Scheduler) :
    (schedEnv sch).query (.getCompletionScheduler .setValue) [] = Res.pure (Value.scheduler sch) :=
  makeEnv_query _ _ _

/-! ## Exposition-only entities ([exec.snd.expos]/3, /11–/22) -/

/-- [exec.snd.expos]/3: the exposition-only entities used by [exec.snd], as listed in the
subclause (names only; each is formalized below or recorded as a gap). -/
def sndExpositionOnlyEntities : List String :=
  ["FWD-ENV", "FWD-ENV-T", "MAKE-ENV", "JOIN-ENV", "COMMON-DOMAIN", "COMPL-DOMAIN", "SCHED-ENV",
   "SET-VALUE", "TRY-EVAL", "TRY-SET-VALUE", "query-with-default", "emplace-from", "on-stop-request",
   "product-type", "valid-specialization", "make-sender", "basic-sender", "impls-for", "default-impls",
   "basic-state", "basic-receiver", "connect-all", "basic-operation", "check-types", "overload-set",
   "not-a-sender", "not-a-scheduler", "decay-copyable-result-datums", "allocator-aware-forward",
   "call-with-default", "inline-attrs"]

theorem sndExpositionOnlyEntities_length : sndExpositionOnlyEntities.length = 31 := by decide

/-- The result datums of a value: a `void` expression carries no datums. -/
def Value.valueArgs : Value → List Value
  | .other .void => []
  | v => [v]

/-- [exec.snd.expos]/11: `SET-VALUE(rcvr, expr)` is `(expr, set_value(rcvr))` if `expr` has
type `void`, otherwise `set_value(rcvr, expr)`. -/
def setValueExp (rcvr : Receiver) (expr : Res Value) : Res Unit :=
  Res.bind expr (fun v => setValue rcvr v.valueArgs)

theorem setValueExp_of_void (rcvr : Receiver) : setValueExp rcvr (Res.pure (.other .void)) = setValue rcvr [] := rfl

theorem setValueExp_of_value (rcvr : Receiver) (v : Value) (hv : v ≠ .other .void) :
    setValueExp rcvr (Res.pure v) = setValue rcvr [v] := by
  simp only [setValueExp, Res.bind, Res.pure]
  unfold Value.valueArgs
  split
  · exact absurd rfl hv
  · rfl

/-- [exec.snd.expos]/11: `TRY-EVAL(rcvr, expr)` is `expr` if not potentially throwing; if
potentially throwing, an exception is caught and the receiver is completed with
`set_error(current_exception())`. -/
def tryEval (potentiallyThrowing : Bool) (rcvr : Receiver) (expr : Res Unit) : Res Unit :=
  if potentiallyThrowing then
    match expr with
    | some (.error _) => setError rcvr (.other .void)
    | r => r
  else expr

theorem tryEval_notThrowing (potentiallyThrowing : Bool) (rcvr : Receiver) (expr : Res Unit)
    (h : potentiallyThrowing = false) : tryEval potentiallyThrowing rcvr expr = expr := by
  simp only [tryEval, h, Bool.false_eq_true, ite_false]

/-- A throwing `expr` makes `TRY-EVAL` complete the receiver with `set_error`. -/
theorem tryEval_throws (rcvr : Receiver) (e : Exception)
    (hset : setError rcvr (.other .void) = Res.pure ()) :
    tryEval true rcvr (Res.throws' e) = Res.pure () := by
  simp only [tryEval, ite_true]
  rw [hset]
  rfl

/-- [exec.snd.expos]/11: `TRY-SET-VALUE(rcvr, expr)` is `TRY-EVAL(rcvr, SET-VALUE(rcvr, expr))`
with `rcvr` evaluated once. -/
def trySetValue (potentiallyThrowing : Bool) (rcvr : Receiver) (expr : Res Value) : Res Unit :=
  tryEval potentiallyThrowing rcvr (setValueExp rcvr expr)

theorem trySetValue_notThrowing (potentiallyThrowing : Bool) (rcvr : Receiver) (expr : Res Value)
    (h : potentiallyThrowing = false) : trySetValue potentiallyThrowing rcvr expr = setValueExp rcvr expr :=
  tryEval_notThrowing _ _ _ h

theorem trySetValue_throws (rcvr : Receiver) (e : Exception)
    (hset : setError rcvr (.other .void) = Res.pure ()) :
    trySetValue true rcvr (Res.throws' e) = Res.pure () := by
  simp only [trySetValue]
  rw [show setValueExp rcvr (Res.throws' e) = Res.throws' e from rfl]
  exact tryEval_throws rcvr e hset

/-- [exec.snd.expos]/12: `query-with-default(Tag, env, value)`: let `e` be `Tag()(env)` if
well-formed, otherwise `static_cast<Default>(value)`. -/
def queryWithDefaultExpr (env : Env) (tag : QueryTag) (fallback : Value) : Res Value :=
  (tryQueryEnvs env tag []).orElse (Res.pure fallback)

/-- [exec.snd.expos]/13: `query-with-default` returns `e`. -/
def queryWithDefault (env : Env) (tag : QueryTag) (fallback : Value) : Res Value := queryWithDefaultExpr env tag fallback

theorem queryWithDefault_of_wellFormed (env : Env) (tag : QueryTag) (fallback : Value)
    (h : (tryQueryEnvs env tag []).wellFormed = true) : queryWithDefault env tag fallback = tryQueryEnvs env tag [] :=
  Res.orElse_wellFormed _ _ h

theorem queryWithDefault_of_illFormed (env : Env) (tag : QueryTag) (fallback : Value)
    (h : tryQueryEnvs env tag [] = Res.illFormed) : queryWithDefault env tag fallback = Res.pure fallback := by
  simp only [queryWithDefault, queryWithDefaultExpr, h, Res.orElse, Res.illFormed]
  rfl

/-- [exec.snd.expos]/14: the `noexcept` clause of `query-with-default` is `noexcept(e)`: the
query throws iff `e` throws, and a fallback never throws. -/
theorem queryWithDefault_exitsWithException (env : Env) (tag : QueryTag) (fallback : Value) :
    (queryWithDefault env tag fallback).exitsWithException = (tryQueryEnvs env tag []).exitsWithException := by
  simp only [queryWithDefault, queryWithDefaultExpr]
  cases h : tryQueryEnvs env tag [] with
  | none => rfl
  | some e => cases e <;> rfl

/-- [exec.snd.expos]/15: `emplace-from<Fun>` wraps a callable `fun` and converts to
`call-result-t<Fun>` by invoking it in place; the conversion is `noexcept` iff `Fun` is
nothrow-callable. -/
structure EmplaceFrom (Fun : Type) where
  /-- the wrapped callable -/
  fun' : Fun

/-- `operator type() && noexcept(nothrow-callable<Fun>)`: the emplaced value is the result of
invoking `fun`. -/
def EmplaceFrom.call {Fun : Type} [Inhabited Fun] (invoke : Fun → Res Value) (e : EmplaceFrom Fun) : Res Value :=
  invoke e.fun'

theorem EmplaceFrom.call_nothrow {Fun : Type} [Inhabited Fun] (invoke : Fun → Res Value) (e : EmplaceFrom Fun)
    (h : (invoke e.fun').exitsWithException = false) : (e.call invoke).exitsWithException = false := h

/-- [exec.snd.expos]/16: `on-stop-request` is a function object whose call requests stop on
the stored `inplace_stop_source`; `operator()` is `noexcept`. -/
structure OnStopRequest (stopSource : Type) (requestStop : stopSource → Res Unit) where
  /-- the stop source to request stop on -/
  stopSrc : stopSource
  /-- `operator()` is `noexcept`: `stop-src.request_stop()` does not throw -/
  nothrow : (requestStop stopSrc).exitsWithException = false

/-- [exec.snd.expos]/17: `product-type<T₀ ... Tₙ>` is a tuple-like exposition-only type
with members `t₀ ... tₙ` of the given types, `get<I>()` and `apply(fn)`. -/
structure ProductType (Ts : List Ty) where
  /-- the members `t₀ ... tₙ`, in order -/
  members : List Value
  /-- each member has its declared type -/
  typed : List.map Value.typeOf members = Ts

/-- [exec.snd.expos]/19: `get<I>(self)` returns `forward_like<Self>(ts...[I])`, the `I`-th member. -/
def ProductType.get {Ts : List Ty} (p : ProductType Ts) (i : Nat) : Option Value :=
  p.members[i]?

theorem ProductType.get_zero {_Ts : List Ty} (v : Value) (vs : List Value) (t : Ty) (ts : List Ty)
    (hty : Value.typeOf v = t) (hvs : List.map Value.typeOf vs = ts) :
    (⟨v :: vs, by simp only [List.map_cons, hty, hvs]⟩ : ProductType (t :: ts)).get 0 = some v := by
  simp only [ProductType.get, List.getElem?_cons_zero]

/-- [exec.snd.expos]/20–/21: `apply(self, fn)` requires the call of `fn` on the members to be
well-formed and is equivalent to `forward<Fn>(fn)(forward_like<Self>(ts)...)`. -/
def ProductType.apply {Ts : List Ty} (p : ProductType Ts) (fn : List Value → Res Value) : Res Value :=
  fn p.members

/-- [exec.snd.expos]/22: `apply` is `noexcept` iff the call in its `return` statement is not
potentially throwing. -/
theorem ProductType.apply_nothrow {Ts : List Ty} (p : ProductType Ts) (fn : List Value → Res Value)
    (h : (fn p.members).exitsWithException = false) : (p.apply fn).exitsWithException = false := h

theorem ProductType.apply_throws {Ts : List Ty} (p : ProductType Ts) (fn : List Value → Res Value)
    (h : (fn p.members).exitsWithException = true) : (p.apply fn).exitsWithException = true := h

/-! ## `basic-sender` and friends ([exec.snd.expos]/23–/49) -/

/-- [exec.snd.expos]/23: `valid-specialization<T, Args...>`: `T<Args...>` is a valid type. -/
def ValidSpecialization (valid : List Ty → Bool) (args : List Ty) : Prop := valid args = true

/-- [exec.snd.expos]/27: `impls-for<Tag>` is a struct whose members `get-env`, `get-state`,
`start` and `complete` implement the algorithm `Tag`. -/
structure ImplsFor (Tag : SenderAlgorithmKind) where
  /-- `get-env(Tag, rcvr)`: the environment of the child receivers -/
  getEnv : Receiver → Env
  /-- `get-state(Tag, rcvr)`: the operation's state -/
  getState : Receiver → Value
  /-- `start(Tag, state, rcvr, children...)`: starts the operation -/
  start : Value → Receiver → List OperationState → Res Unit
  /-- `complete(Tag, index, state, rcvr, Tag', args...)`: completes on behalf of a child -/
  complete : Nat → Value → Receiver → CompletionTag → List Value → Res Unit

/-- [exec.snd.expos]/35–/39: the default implementations: `get-env` forwards the receiver's
environment, `get-state` decay-copies the data, `start` starts all children, and `complete`
forwards the completion to the receiver. -/
def defaultImpls (Tag : SenderAlgorithmKind) : ImplsFor Tag where
  getEnv := fun rcvr => rcvr.env
  getState := fun _ => .other .void
  start := fun _ _ children =>
    children.foldl (fun acc op => Res.bind acc (fun _ => op.start)) (Res.pure ())
  complete := fun _ _ rcvr tag args =>
    match tag with
    | .setValue => setValue rcvr args
    | .setError => setError rcvr (args.headD default)
    | .setStopped => setStopped rcvr

/-- [exec.snd.expos]/39: the default `complete` with `set_value` is `set_value(rcvr, args...)`. -/
theorem defaultImpls_complete_value (Tag : SenderAlgorithmKind) (i : Nat) (s : Value) (rcvr : Receiver)
    (args : List Value) : (defaultImpls Tag).complete i s rcvr .setValue args = setValue rcvr args := rfl

/-- [exec.snd.expos]/36: the default `get-env` is the receiver's environment. -/
theorem defaultImpls_getEnv (Tag : SenderAlgorithmKind) (rcvr : Receiver) : (defaultImpls Tag).getEnv rcvr = rcvr.env := rfl

/-- [exec.snd.expos]/38: the default `start` starts every child operation, in order. -/
theorem defaultImpls_start_nil (Tag : SenderAlgorithmKind) (s : Value) (rcvr : Receiver) :
    (defaultImpls Tag).start s rcvr [] = Res.pure () := rfl

/-- Folding the default `start` over a list of children never introduces an exit when no
child's `start` throws ([exec.snd.expos]/38). -/
theorem defaultImpls_start_exitsWithException (_Tag : SenderAlgorithmKind) (_s : Value) :
    ∀ (ops : List OperationState) (acc : Res Unit), (∀ op ∈ ops, op.start.exitsWithException = false) →
      (List.foldl (fun a op => Res.bind a (fun _ => op.start)) acc ops).exitsWithException = acc.exitsWithException := by
  intro ops
  induction ops with
  | nil => intro acc _; rfl
  | cons op ops ih =>
      intro acc h
      rw [List.foldl_cons]
      rw [ih _ (fun op' hop' => h op' (List.mem_cons_of_mem _ hop'))]
      cases hacc : acc with
      | none => rfl
      | some e =>
          cases e
          · rfl
          · exact h op (List.mem_cons_self ..)

/-- [exec.snd.expos]/38: the default `start` of one child is that child's `start`. -/
theorem defaultImpls_start_singleton (Tag : SenderAlgorithmKind) (s : Value) (rcvr : Receiver)
    (op : OperationState) : (defaultImpls Tag).start s rcvr [op] = op.start := rfl

/-- [exec.snd.expos]/38: the default `start` of `op :: ops` folds the children's `start`
operations in order starting from `op.start`. -/
theorem defaultImpls_start_cons (Tag : SenderAlgorithmKind) (s : Value) (rcvr : Receiver)
    (op : OperationState) (ops : List OperationState) :
    (defaultImpls Tag).start s rcvr (op :: ops) =
      List.foldl (fun a o => Res.bind a (fun _ => o.start)) op.start ops := rfl

/-- The default `start` does not throw when no child's `start` throws. -/
theorem defaultImpls_start_nothrow (Tag : SenderAlgorithmKind) (s : Value) (rcvr : Receiver)
    (ops : List OperationState) (h : ∀ op ∈ ops, op.start.exitsWithException = false) :
    ((defaultImpls Tag).start s rcvr ops).exitsWithException = false :=
  defaultImpls_start_exitsWithException Tag s ops (Res.pure ()) h

structure BasicSender (Tag : SenderAlgorithmKind) where
  /-- `data`, of the decayed type -/
  data : Value
  /-- `children`, of the decayed types -/
  children : List Sender

/-- [exec.snd.expos]/25 -/
def makeSender (tag : SenderAlgorithmKind) (data : Value) (children : List Sender) : BasicSender tag :=
  { data := data, children := children }

/-- [exec.snd.expos]/26: the default template argument for `Data` denotes an unspecified empty
trivially copyable class type that models `semiregular`. -/
def makeSenderDefaultData : Value := .other .void

theorem makeSenderDefaultData_empty : Value.typeOf makeSenderDefaultData = .void := rfl

/-- [exec.snd.expos]/28: `basic-state<Sndr, Rcvr>` holds the receiver and the state; its
constructor is `noexcept` iff `get-state` is nothrow-callable or the state is nothrow
constructible from its result. -/
structure BasicState (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (rcvr : Receiver) where
  /-- the receiver, as a subobject -/
  rcvr : Receiver := rcvr
  /-- `state-type<Sndr, Rcvr>` -/
  state : Value := impls.getState rcvr

/-- The `noexcept` clause of `basic-state`'s constructor. -/
def BasicState.noexcept (impls : ImplsFor tag) (rcvr : Receiver) : Prop :=
  Res.MandateNoThrow (impls.getState rcvr |> Res.pure)

/-- [exec.snd.expos]/29: `basic-receiver<Sndr, Rcvr, Index>` is the receiver given to the
`Index`-th child; its completion functions delegate to `complete(Index, ...)` and are
`noexcept`; `get_env()` returns `env-type<Index, Sndr, Rcvr>`. -/
def basicReceiver (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (op : OperationState) (state : Value)
    (index : Nat) : Receiver :=
  { env := impls.getEnv op.rcvr
    valueHandler := fun args => impls.complete index state op.rcvr .setValue args
    errorHandler := fun e => impls.complete index state op.rcvr .setError [e]
    stoppedHandler := impls.complete index state op.rcvr .setStopped [] }

theorem basicReceiver_env (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (op : OperationState)
    (state : Value) (index : Nat) : (basicReceiver tag impls op state index).env = impls.getEnv op.rcvr := rfl

/-- A basic receiver is a receiver of every completion its implementation accepts without throwing. -/
theorem basicReceiver_hasCompletions (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (op : OperationState)
    (state : Value) (index : Nat) (cs : CompletionSignatures)
    (h : ∀ t args, (impls.complete index state op.rcvr t args).exitsWithException = false) :
    HasCompletions (basicReceiver tag impls op state index) cs := by
  intro sig _
  exact ⟨fun _ => h .setValue _, fun _ => h .setError _, fun _ => h .setStopped _⟩

/-- The result of `connect(sndr, rcvr)`: an operation state, or ill-formed. -/
def connectResult (sndr : Sender) (rcvr : Receiver) : Res OperationState := Res.pure (sndr.connect rcvr)

/-- [exec.snd.expos]/30: `connect-all(op, sndr, Is...)` connects each child of `sndr` to
`basic-receiver<Sndr, Rcvr, Is>{op}`, producing a `product-type` of the inner operations. -/
def connectAll (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (children : List Sender) (rcvr : Receiver) :
    List OperationState :=
  children.mapIdx (fun i c => c.connect (basicReceiver tag impls { rcvr := rcvr } (impls.getState rcvr) i))

theorem connectAll_nil (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (rcvr : Receiver) :
    connectAll tag impls [] rcvr = [] := rfl

/-- [exec.snd.expos]/31–/32: the `connect-all` lambda is well-formed, and `noexcept`, when every
`connect(child, basic-receiver<Sndr, Rcvr, Is>{op})` is; the constraint and the `noexcept`
clause are the conjunction over the children. -/
def ConnectAllWellFormed (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (children : List Sender)
    (rcvr : Receiver) (connectOk : Sender → Receiver → Bool) : Prop :=
  ∀ c ∈ children, ∀ i, connectOk c (basicReceiver tag impls { rcvr := rcvr } (impls.getState rcvr) i) = true

theorem connectAllWellFormed_of_all (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (children : List Sender)
    (rcvr : Receiver) (connectOk : Sender → Receiver → Bool)
    (h : ∀ c ∈ children, ∀ i, connectOk c (basicReceiver tag impls { rcvr := rcvr } (impls.getState rcvr) i) = true) :
    ConnectAllWellFormed tag impls children rcvr connectOk := fun c hc => h c hc

/-- [exec.snd.expos]/33: `basic-operation<Sndr, Rcvr>` is the operation state holding
`inner-ops` (the `connect-all` result) and `basic-state`; `start` invokes `start(Tag, ...)`. -/
def basicOperation (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (children : List Sender) (rcvr : Receiver) :
    OperationState :=
  { rcvr := rcvr
    start := impls.start (impls.getState rcvr) rcvr (connectAll tag impls children rcvr)
    completionSchedulers := fun _ => [] }

/-- The receiver stored in a basic operation is the connected receiver. -/
theorem basicOperation_rcvr (tag : SenderAlgorithmKind) (impls : ImplsFor tag) (children : List Sender)
    (rcvr : Receiver) : (basicOperation tag impls children rcvr).rcvr = rcvr := rfl

/-- [exec.snd.expos]/34: the `noexcept` clause of `basic-operation`'s constructor is the
conjunction of `basic-state`'s and `connect-all`'s. -/
def BasicOperation.noexcept (impls : ImplsFor tag) (children : List Sender) (rcvr : Receiver) : Prop :=
  (BasicState.noexcept impls rcvr) ∧
    ConnectAllWellFormed tag impls children rcvr (fun c r => !(connectResult c r).exitsWithException)

/-- [exec.snd.expos]/40–/41: `check-types<Sndr, Env...>`: for each child `child-type<Sndr, Is>`,
`get_completion_signatures<Child, FWD-ENV-T<Env>...>()` is evaluated (a hard error if
ill-formed or throwing). -/
def checkTypes (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) : Bool :=
  b.children.all (fun c => envs.all (fun env => (c.sigs (fwdEnvT env)).wellFormed = true ∧ (c.sigs (fwdEnvT env)).exitsWithException = false))

theorem checkTypes_of_nil (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) (h : b.children = []) :
    checkTypes b fwdEnvT envs = true := by
  simp only [checkTypes, h, List.all_nil]

/-- [exec.snd.expos]/42 (note): `check-types` is either ill-formed, or exits with an exception,
or is a core constant expression; in the last case the pack `Sndr, Env...` uniquely determines
a set of completion signatures. -/
inductive CheckTypesOutcome where
  /-- the expression is ill-formed -/
  | illFormed
  /-- the evaluation exits with an exception -/
  | exits
  /-- the expression is a core constant expression -/
  | coreConstant

/-- Whether any child's completion signatures in the forwarded environments throw. -/
def checkTypesExits (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) : Bool :=
  b.children.any (fun c => envs.any (fun env => (c.sigs (fwdEnvT env)).exitsWithException = true))

def checkTypesOutcome (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) : CheckTypesOutcome :=
  if checkTypes b fwdEnvT envs then .coreConstant
  else if checkTypesExits b fwdEnvT envs then .exits else .illFormed

theorem checkTypes_notExits (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env)
    (h : checkTypes b fwdEnvT envs = true) : checkTypesExits b fwdEnvT envs = false := by
  simp only [checkTypesExits]
  cases hb : b.children.any (fun c => envs.any (fun env => (c.sigs (fwdEnvT env)).exitsWithException = true)) with
  | false => rfl
  | true =>
      obtain ⟨c, hc, hexit⟩ := List.any_eq_true.mp hb
      obtain ⟨env, henv, hexit'⟩ := List.any_eq_true.mp hexit
      have hall := List.all_eq_true.mp h c hc
      have hall' := List.all_eq_true.mp hall env henv
      simp only [decide_eq_true_eq] at hall' hexit'
      rw [hexit'] at hall'
      simp at hall'

theorem checkTypesOutcome_coreConstant_iff (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) :
    checkTypesOutcome b fwdEnvT envs = .coreConstant ↔ checkTypes b fwdEnvT envs = true := by
  by_cases hc : checkTypes b fwdEnvT envs = true
  · simp [checkTypesOutcome, hc]
  · have hf : checkTypes b fwdEnvT envs = false := by
      cases hb : checkTypes b fwdEnvT envs with
      | false => rfl
      | true => exact absurd hb hc
    simp only [checkTypesOutcome, hf, Bool.false_eq_true, ite_false]
    split
    · simp
    · simp

/-- [exec.snd.expos]/42 (note): the three outcomes of `check-types` are exhaustive. -/
theorem checkTypesOutcome_cases (b : BasicSender tag) (fwdEnvT : Env → Env) (envs : List Env) :
    checkTypesOutcome b fwdEnvT envs = .coreConstant ∨ checkTypesOutcome b fwdEnvT envs = .exits ∨
      checkTypesOutcome b fwdEnvT envs = .illFormed := by
  simp only [checkTypesOutcome]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- [exec.snd.expos]/43: `basic-sender<Tag, Data, Child...>` has `sender_concept = sender_tag`;
`get_env()` is `impls-for<Tag>::get-env`; `connect` returns `basic-operation<Self, Rcvr>`;
`get_completion_signatures` is `CS` as specified below. -/
def basicSenderCS (b : BasicSender tag) (_impls : ImplsFor tag) (env : Env) : CompletionSignatures :=
  if checkTypes b id [env] then
    { sigs := b.children.flatMap (fun c => (c.sigs env).value?.map (·.sigs) |>.getD []) }
  else { sigs := [] }

theorem basicSenderCS_of_coreConstant (b : BasicSender tag) (impls : ImplsFor tag) (env : Env)
    (h : checkTypes b id [env] = true) :
    basicSenderCS b impls env = { sigs := b.children.flatMap (fun c => (c.sigs env).value?.map (·.sigs) |>.getD []) } := by
  simp only [basicSenderCS, h, ite_true]

theorem basicSenderCS_of_notCoreConstant (b : BasicSender tag) (impls : ImplsFor tag) (env : Env)
    (h : checkTypes b id [env] = false) : basicSenderCS b impls env = { sigs := [] } := by
  simp only [basicSenderCS, h, Bool.false_eq_true, ite_false]

/-- [exec.snd.expos]/47 -/
def BasicSender.asSender (b : BasicSender tag) (impls : ImplsFor tag) : Sender :=
  { attrs := impls.getEnv default
    sigs := fun env => Res.pure (basicSenderCS b impls env)
    connect := basicOperation tag impls b.children }

/-- [exec.snd.expos]/24: the mandates of `make-sender(tag, data, child...)`: `semiregular<Tag>`,
`movable-value<Data>`, `sender<Child>...`, and `dependent_sender<Sndr> || sender_in<Sndr>`
for the resulting `basic-sender`. -/
structure MakeSenderMandates (semiregular : Ty → Bool) (movableValue : Value → Bool) (isSender : Sender → Bool)
    (tag : SenderAlgorithmKind) (data : Value) (children : List Sender)
    (sndrIn : Sender → Bool) (dependent : Sender → Bool) : Prop where
  /-- `semiregular<Tag>` -/
  semiregularTag : semiregular (.entity tag.ctorIdx) = true
  /-- `movable-value<Data>` -/
  movableData : movableValue data = true
  /-- `sender<Child>...` -/
  senders : children.all isSender = true
  /-- `dependent_sender<Sndr> || sender_in<Sndr>` for the resulting `basic-sender` -/
  senderOk : dependent (makeSender tag data children |>.asSender (defaultImpls tag)) = true ∨
    sndrIn (makeSender tag data children |>.asSender (defaultImpls tag)) = true

/-- A `basic-sender` stores its receiver: every completion operation applies to `rcvr`. -/
theorem BasicSender.completionOperationsOnReceiver (b : BasicSender tag) (impls : ImplsFor tag) (rcvr : Receiver) :
    CompletionOperationsOnReceiver (b.asSender impls) rcvr := by
  unfold CompletionOperationsOnReceiver
  exact basicOperation_rcvr tag impls b.children rcvr

/-- [exec.snd.expos]/46: the `noexcept` clause of `basic-sender::connect` is
`is_nothrow_constructible_v<basic-operation<Self, Rcvr>, Self, Rcvr>`: `connect` does not
throw iff the implementation's `start` does not throw. -/
theorem basicSender_connect_noexcept (b : BasicSender tag) (impls : ImplsFor tag) (rcvr : Receiver) :
    ((b.asSender impls).connect rcvr).start.exitsWithException =
      (impls.start (impls.getState rcvr) rcvr (connectAll tag impls b.children rcvr)).exitsWithException := by
  simp only [BasicSender.asSender]
  rfl

/-- [exec.snd.expos]/47: `CS`, the completion signatures of a `basic-sender`: if
`CHECK-TYPES()` is a core constant expression, the signatures of the completion operations
potentially evaluated by `op.start()`, i.e. the children's signatures; otherwise
`completion_signatures<>`. -/
theorem basicSenderCS_determined (b : BasicSender tag) (impls impls' : ImplsFor tag) (env : Env)
    (_h : checkTypes b id [env] = true) : basicSenderCS b impls env = basicSenderCS b impls' env := by
  simp only [basicSenderCS]

/-- [exec.snd.expos]/48–/49: `get_completion_signatures()` is constrained on `CHECK-TYPES()`
being well-formed and is equivalent to `CHECK-TYPES(); return CS()`. -/
def basicSenderGetCompletionSignatures (b : BasicSender tag) (impls : ImplsFor tag) (env : Env) :
    Res CompletionSignatures :=
  if checkTypes b id [env] then Res.pure (basicSenderCS b impls env) else Res.illFormed

theorem basicSenderGetCompletionSignatures_of_coreConstant (b : BasicSender tag) (impls : ImplsFor tag) (env : Env)
    (h : checkTypes b id [env] = true) :
    basicSenderGetCompletionSignatures b impls env = Res.pure (basicSenderCS b impls env) := by
  simp only [basicSenderGetCompletionSignatures, h, ite_true]

theorem basicSenderGetCompletionSignatures_asSender (b : BasicSender tag) (impls : ImplsFor tag) (env : Env) :
    (b.asSender impls).sigs env = Res.pure (basicSenderCS b impls env) := rfl

/-- [exec.snd.expos]/45: an expression of type `basic-sender` is usable as the initializer of a
structured binding: its members are the tag, the data and the children. -/
def BasicSender.members (b : BasicSender tag) : List Value :=
  .other (.entity tag.ctorIdx) :: b.data :: b.children.map (fun c => .other c.attrs.ty)

theorem BasicSender.members_typeOf (b : BasicSender tag) :
    List.map Value.typeOf b.members = .entity tag.ctorIdx :: Value.typeOf b.data :: b.children.map (fun c => c.attrs.ty) := by
  simp only [BasicSender.members, List.map_cons, List.map_map]
  rfl

def BasicSender.toProductType (b : BasicSender tag) : ProductType (List.map Value.typeOf b.members) :=
  ⟨b.members, rfl⟩

theorem BasicSender.toProductType_get (b : BasicSender tag) :
    (b.toProductType).get 1 = some b.data := by
  simp only [BasicSender.toProductType, ProductType.get, BasicSender.members, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- [exec.snd.expos]/50: `overload-set<Fns...>` is a function object whose call dispatches to
the first callable `Fn` in `Fns...`. -/
def OverloadSet (Fns : List (List Value → Res Value)) (args : List Value) : Res Value :=
  match Fns with
  | [] => Res.illFormed
  | f :: fs => if (f args).wellFormed then f args else OverloadSet fs args

theorem OverloadSet_single (f : List Value → Res Value) (args : List Value) (h : (f args).wellFormed = true) :
    OverloadSet [f] args = f args := by
  simp only [OverloadSet, h, ite_true]

theorem OverloadSet_nil (args : List Value) : OverloadSet [] args = Res.illFormed := rfl

/-- [exec.snd.expos]/51: `not-a-sender` has `sender_concept = sender_tag` and a
`get_completion_signatures` that throws (so it is never a valid sender). -/
def notASender : Sender :=
  { attrs := Env.empty, sigs := fun _ => Res.throws' ⟨.other .void⟩, connect := fun rcvr => { rcvr := rcvr } }

theorem notASender_throws (env : Env) : (notASender.sigs env).exitsWithException = true := rfl

/-- [exec.snd.expos]/52: `not-a-scheduler` has `scheduler_concept = scheduler_tag` and a
`schedule` returning `not-a-sender`. -/
def notASchedulerSchedule : Env → Res Sender := fun _ => Res.pure notASender

theorem notASchedulerSchedule_throws (sch : Env) :
    ((notASchedulerSchedule sch).value?.map (·.sigs Env.empty) |>.getD (Res.pure default)).exitsWithException = true := rfl

/-- [exec.snd.expos]/53: `decay-copyable-result-datums(cs)` throws unless every signature's
result datums are decay-copyable. -/
def decayCopyableResultDatums (decayCopyable : Ty → Bool) (cs : CompletionSignatures) : Res Unit :=
  if cs.sigs.all (fun sig => sig.args.all decayCopyable) then Res.pure () else Res.throws' ⟨.other .void⟩

theorem decayCopyableResultDatums_of_all (decayCopyable : Ty → Bool) (cs : CompletionSignatures)
    (h : cs.sigs.all (fun sig => sig.args.all decayCopyable) = true) :
    decayCopyableResultDatums decayCopyable cs = Res.pure () := by
  simp only [decayCopyableResultDatums, h, ite_true]

theorem decayCopyableResultDatums_throws (decayCopyable : Ty → Bool) (cs : CompletionSignatures)
    (h : cs.sigs.all (fun sig => sig.args.all decayCopyable) = false) :
    decayCopyableResultDatums decayCopyable cs = Res.throws' ⟨.other .void⟩ := by
  simp only [decayCopyableResultDatums, h, Bool.false_eq_true, ite_false]

/-! ## Allocator-aware utilities ([exec.snd.expos]/54–/61) -/

/-- [exec.snd.expos]/54–/55: `allocator-aware-forward(obj, context)` creates a new object of
`remove_cvref_t<T>` from `obj` or forwards `obj`, depending on whether the environment of
`context` provides an allocator. -/
def allocatorAwareForward (obj : Value) (isProductType : Value → Bool)
    (allocOf : Env → Option Value) (context : Env) (makeWithAllocator : Value → Value → Value → Value) : Value :=
  match allocOf context with
  | none => obj
  | some alloc =>
      if isProductType obj then
        match obj with
        | .other _ => makeWithAllocator obj obj alloc
        | v => v
      else makeWithAllocator obj obj alloc

theorem allocatorAwareForward_of_noAllocator (obj : Value) (isProductType : Value → Bool)
    (allocOf : Env → Option Value) (context : Env) (h : allocOf context = none)
    (makeWithAllocator : Value → Value → Value → Value) :
    allocatorAwareForward obj isProductType allocOf context makeWithAllocator = obj := by
  simp only [allocatorAwareForward, h]

theorem allocatorAwareForward_of_allocator_notProduct (obj : Value) (isProductType : Value → Bool)
    (allocOf : Env → Option Value) (context : Env) (alloc : Value) (h : allocOf context = some alloc)
    (hp : isProductType obj = false) (makeWithAllocator : Value → Value → Value → Value) :
    allocatorAwareForward obj isProductType allocOf context makeWithAllocator = makeWithAllocator obj obj alloc := by
  simp only [allocatorAwareForward, h, hp, Bool.false_eq_true, ite_false]

/-- [exec.snd.expos]/56: `call-with-default(fn, value, args...)`: `expr` is `fn(args...)` if
well-formed, otherwise `static_cast<Default>(value)`. -/
def callWithDefaultExpr (fn : List Value → Res Value) (fallback : Value) (args : List Value) : Res Value :=
  (fn args).orElse (Res.pure fallback)

/-- [exec.snd.expos]/57: `call-with-default` returns `expr`. -/
def callWithDefault (fn : List Value → Res Value) (fallback : Value) (args : List Value) : Res Value :=
  callWithDefaultExpr fn fallback args

theorem callWithDefault_of_wellFormed (fn : List Value → Res Value) (fallback : Value) (args : List Value)
    (h : (fn args).wellFormed = true) : callWithDefault fn fallback args = fn args :=
  Res.orElse_wellFormed _ _ h

theorem callWithDefault_of_illFormed (fn : List Value → Res Value) (fallback : Value) (args : List Value)
    (h : fn args = Res.illFormed) : callWithDefault fn fallback args = Res.pure fallback := by
  simp only [callWithDefault, callWithDefaultExpr, h, Res.orElse, Res.illFormed]
  rfl

/-- [exec.snd.expos]/58: the `noexcept` clause of `call-with-default` is `noexcept(expr)`: the
call throws iff `fn(args...)` throws; an ill-formed call yields the non-throwing fallback. -/
theorem callWithDefault_exitsWithException (fn : List Value → Res Value) (fallback : Value) (args : List Value) :
    (callWithDefault fn fallback args).exitsWithException = (fn args).exitsWithException := by
  simp only [callWithDefault, callWithDefaultExpr]
  cases h : fn args with
  | none => rfl
  | some e => cases e <;> rfl

/-- [exec.snd.expos]/59–/61: `inline-attrs<Tag>{}.query(get_completion_scheduler<Tag>, env)` is
`get_scheduler(env)` and `.query(get_completion_domain<Tag>, env)` is `get_domain(env)`. -/
def inlineAttrs (tag : CompletionTag) (env : Env) : Env :=
  joinEnv (makeEnv (.getCompletionScheduler tag) ((getScheduler env).value?.getD (.other .void)))
    (makeEnv (.getCompletionDomain (some tag)) (Value.domain ((getDomain env).value?.getD .defaultDomain)))

theorem inlineAttrs_completionScheduler (tag : CompletionTag) (env : Env) (s : Scheduler)
    (h : getScheduler env = Res.pure (Value.scheduler s)) :
    (inlineAttrs tag env).query (.getCompletionScheduler tag) [] = Res.pure (Value.scheduler s) := by
  have hw : ((makeEnv (.getCompletionScheduler tag) ((getScheduler env).value?.getD (.other .void))).query
      (.getCompletionScheduler tag) []).wellFormed = true := by
    rw [makeEnv_query]
    rfl
  show ((joinEnv _ _).query (.getCompletionScheduler tag) []) = _
  rw [joinEnv_of_wellFormed _ _ _ _ hw, makeEnv_query]
  simp only [Res.value?, Res.pure, Option.getD_some, h]

theorem inlineAttrs_completionDomain (tag : CompletionTag) (env : Env) (d : DomainTag)
    (h : getDomain env = Res.pure d) :
    (inlineAttrs tag env).query (.getCompletionDomain (some tag)) [] = Res.pure (Value.domain d) := by
  have hw : ((makeEnv (.getCompletionScheduler tag) ((getScheduler env).value?.getD (.other .void))).query
      (.getCompletionDomain (some tag)) []).wellFormed = false := by
    rw [makeEnv_query_other _ _ _ _ (by simp)]
    rfl
  show ((joinEnv _ _).query (.getCompletionDomain (some tag)) []) = _
  rw [joinEnv_of_illFormed _ _ _ _ (makeEnv_query_other _ _ _ _ (by simp)), makeEnv_query]
  simp only [Res.value?, Res.pure, Option.getD_some, h]

end CppStd.Exec.Part01
