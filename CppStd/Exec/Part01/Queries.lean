import CppStd.Exec.Part01.AsyncOps

/-!
# [exec.queries] Queries, [exec.fwd.env] `forwarding_query`, and the `get_*` queries

Query objects are modelled as `Env` values whose `query` answers the
`forwarding_query` tag; a query `tag(env)` applied to a queryable object `env`
is a function `Env → Res Value` (or `Res Env` for `execution::get_env`).
Packs of extra environments `envs...` are passed to queries by type identity.
-/

namespace CppStd.Exec.Part01

/-! ## [exec.queries.expos]: `TRY-QUERY` and `HIDE-SCHED` -/

/-- [exec.queries.expos]/2: `TRY-QUERY(q, tag, args...)` is
`AS-CONST(q).query(tag, args...)` when that expression is well-formed, and
`AS-CONST(q).query(tag)` otherwise. A thrown exception is not a fallback
case. -/
def tryQuery (o : Env) (q : QueryTag) (args : List Value) : Res Value :=
  match Env.asConst o |>.query q args with
  | none => Env.asConst o |>.query q []
  | r => r

@[simp] theorem tryQuery_of_wellFormed (o : Env) (q : QueryTag) (args : List Value)
    (h : (Env.asConst o).query q args ≠ Res.illFormed) : tryQuery o q args = (Env.asConst o).query q args := by
  simp only [tryQuery]
  cases hq : (Env.asConst o).query q args with
  | none => exact absurd hq h
  | some r => rfl

@[simp] theorem tryQuery_of_illFormed (o : Env) (q : QueryTag) (args : List Value)
    (h : (Env.asConst o).query q args = Res.illFormed) : tryQuery o q args = (Env.asConst o).query q [] := by
  simp only [tryQuery]
  cases hq : (Env.asConst o).query q args with
  | none => rfl
  | some r => exact absurd hq (fun hc => nomatch h.symm.trans hc)

/-- An exception thrown by the query propagates out of `TRY-QUERY`. -/
theorem tryQuery_of_throws (o : Env) (q : QueryTag) (args : List Value) (e : Exception)
    (h : (Env.asConst o).query q args = Res.throws' e) : tryQuery o q args = Res.throws' e :=
  (tryQuery_of_wellFormed o q args (by rw [Env.asConst_query] at h; simp [h, Res.throws', Res.illFormed])).trans h

/-- [exec.queries.expos]/2: `TRY-QUERY` evaluates `args...` even when the
query with arguments is not well-formed; the evaluation of the arguments
precedes the query. -/
def tryQueryWithEval (evalArgs : List Value → Res Unit) (o : Env) (q : QueryTag) (args : List Value) :
    Res Value := Res.bind (evalArgs args) (fun _ => tryQuery o q args)

theorem tryQueryWithEval_of_evalThrows (evalArgs : List Value → Res Unit) (o : Env) (q : QueryTag)
    {args : List Value} (e : Exception) (h : evalArgs args = Res.throws' e) :
    tryQueryWithEval evalArgs o q args = Res.throws' e := by
  simp only [tryQueryWithEval, h, Res.bind]
  rfl

theorem tryQueryWithEval_of_evalPure (evalArgs : List Value → Res Unit) (o : Env) (q : QueryTag)
    {args : List Value} (h : evalArgs args = Res.pure ()) :
    tryQueryWithEval evalArgs o q args = tryQuery o q args := by
  simp only [tryQueryWithEval, h, Res.bind]
  rfl

/-- The pack of extra environments `envs...` of a query, passed to the query
object by type identity. -/
def envArgs (envs : List Env) : List Value := envs.map (fun e => Value.other e.ty)

/-- `TRY-QUERY(q, tag, envs...)` with a pack of environments as arguments. -/
def tryQueryEnvs (o : Env) (q : QueryTag) (envs : List Env) : Res Value :=
  tryQuery o q (envArgs envs)

theorem tryQueryEnvs_nil (o : Env) (q : QueryTag) : tryQueryEnvs o q [] = tryQuery o q [] := rfl

/-- [exec.queries.expos]/3: `HIDE-SCHED(q)` is an object whose `query(tag, args...)`
is ill-formed when `tag` is `get_scheduler_t` or `get_domain_t`, and is
`q.query(tag, args...)` otherwise. -/
def hide (f : QueryTag → List Value → Res Value) : QueryTag → List Value → Res Value :=
  fun tag args => if tag = QueryTag.getScheduler || tag = QueryTag.getDomain then Res.illFormed else f tag args

@[simp] theorem hide_idem (f : QueryTag → List Value → Res Value) : hide (hide f) = hide f := by
  funext tag args
  by_cases h : tag = QueryTag.getScheduler || tag = QueryTag.getDomain
  · simp [hide, h]
  · simp [hide, h]

def hideSched (o : Env) : Env :=
  { o with
    query := hide o.query
    queryConst := hide o.queryConst }

@[simp] theorem hideSched_getScheduler (o : Env) (args : List Value) :
    (hideSched o).query .getScheduler args = Res.illFormed := by cases o; rfl

@[simp] theorem hideSched_getDomain (o : Env) (args : List Value) :
    (hideSched o).query .getDomain args = Res.illFormed := by cases o; rfl

@[simp] theorem hideSched_getScheduler_const (o : Env) (args : List Value) :
    (hideSched o).queryConst .getScheduler args = Res.illFormed := by cases o; rfl

@[simp] theorem hideSched_getDomain_const (o : Env) (args : List Value) :
    (hideSched o).queryConst .getDomain args = Res.illFormed := by cases o; rfl

theorem hideSched_other (o : Env) {tag : QueryTag} (args : List Value)
    (h1 : tag ≠ QueryTag.getScheduler) (h2 : tag ≠ QueryTag.getDomain) :
    (hideSched o).query tag args = o.query tag args := by
  cases o
  simp only [hideSched, hide]
  simp [h1, h2]

theorem hideSched_other_const (o : Env) {tag : QueryTag} (args : List Value)
    (h1 : tag ≠ QueryTag.getScheduler) (h2 : tag ≠ QueryTag.getDomain) :
    (hideSched o).queryConst tag args = o.queryConst tag args := by
  cases o
  simp only [hideSched, hide]
  simp [h1, h2]

theorem hideSched_scheduler (o : Env) : (hideSched o).scheduler? = o.scheduler? := rfl

/-- `HIDE-SCHED` is idempotent. -/
theorem hideSched_idem (o : Env) : hideSched (hideSched o) = hideSched o := by
  cases o with
  | mk => simp only [hideSched, hide_idem]

/-! ## Query objects and `forwarding_query` -/

/-- Whether the query object for a tag answers `forwarding_query` with `true`. -/
def isForwardingTag : QueryTag → Bool
  | .forwardingQuery => false
  | .getAllocator => true
  | .getSchedulerAllocator => true
  | .getStopToken => true
  | .getDomain => true
  | .getScheduler => true
  | .getStartScheduler => true
  | .getDelegationScheduler => true
  | .getForwardProgressGuarantee => true
  | .getCompletionScheduler _ => true
  | .getCompletionDomain _ => true
  | .getAwaitCompletionAdaptor => true
  | .user _ => false

/-- Identity numbers of the completion tags, used in `QueryTag.typeId`. -/
def CompletionTag.typeId : CompletionTag → Nat
  | .setValue => 1 | .setError => 2 | .setStopped => 3

/-- The identity of a query tag's type, used as the type of its query object. -/
def QueryTag.typeId : QueryTag → Nat
  | .forwardingQuery => 100 | .getAllocator => 101 | .getSchedulerAllocator => 102
  | .getStopToken => 103 | .getDomain => 104 | .getScheduler => 105 | .getStartScheduler => 106
  | .getDelegationScheduler => 107 | .getForwardProgressGuarantee => 108
  | .getCompletionScheduler t => 110 + t.typeId | .getCompletionDomain t => 120 + (t.map (·.typeId)).getD 0
  | .getAwaitCompletionAdaptor => 130 | .user n => 1000 + n


/-- The query object denoted by a name such as `get_allocator`: it answers
`forwarding_query` as stated in [exec.queries] and no other query. -/
def queryObject (t : QueryTag) : Env :=
  { ty := .entity t.typeId
    query := fun q _ => if q = QueryTag.forwardingQuery then Res.pure (Value.bool (isForwardingTag t)) else Res.illFormed
    queryConst := fun q _ => if q = QueryTag.forwardingQuery then Res.pure (Value.bool (isForwardingTag t)) else Res.illFormed }

theorem queryObject_forwarding (t : QueryTag) :
    (queryObject t).query .forwardingQuery [] = Res.pure (Value.bool (isForwardingTag t)) := by
  simp [queryObject]

theorem queryObject_noOtherQuery (t : QueryTag) {q : QueryTag} (args : List Value) (h : q ≠ QueryTag.forwardingQuery) :
    (queryObject t).query q args = Res.illFormed := by simp [queryObject, h]

theorem queryObject_constCorrect (t : QueryTag) : (queryObject t).ConstCorrect := fun _ _ => rfl

/-- [exec.fwd.env]/2: `forwarding_query(q)` for a query object `q` of type `Q`:
`MANDATE-NOTHROW(q.query(forwarding_query))` if well-formed (a `bool`),
otherwise `true` if `Q` is derived from `forwarding_query_t`, otherwise `false`. -/
def forwardingQuery (derivedFromForwardingQuery : Ty → Bool) (o : Env) : Res Bool :=
  match o.query QueryTag.forwardingQuery [] with
  | none => Res.pure (derivedFromForwardingQuery o.ty)
  | some (.error e) => Res.throws' e
  | some (.ok v) =>
      match v with
      | .bool b => Res.pure b
      | _ => Res.illFormed

@[simp] theorem forwardingQuery_of_illFormed (d : Ty → Bool) (o : Env)
    (h : o.query .forwardingQuery [] = Res.illFormed) :
    forwardingQuery d o = Res.pure (d o.ty) := by rw [forwardingQuery, h]; rfl

@[simp] theorem forwardingQuery_of_bool (d : Ty → Bool) (o : Env) (b : Bool)
    (h : o.query .forwardingQuery [] = Res.pure (Value.bool b)) : forwardingQuery d o = Res.pure b := by
  rw [forwardingQuery, h]; rfl

/-- The mandate of [exec.fwd.env]/2: a well-formed `q.query(forwarding_query)` has
type `bool`; a value of another type makes `forwarding_query(q)` ill-formed. -/
theorem forwardingQuery_illFormed_of_nonBool (d : Ty → Bool) (o : Env) (v : Value) (h : v ≠ Value.bool true)
    (hv : v ≠ Value.bool false) (hq : o.query .forwardingQuery [] = Res.pure v) :
    forwardingQuery d o = Res.illFormed := by
  simp only [forwardingQuery, hq]
  cases v with
  | bool b => cases b <;> simp_all
  | _ => rfl

/-- An exception thrown by `q.query(forwarding_query)` propagates (violating the mandate). -/
theorem forwardingQuery_of_throws (d : Ty → Bool) (o : Env) (e : Exception)
    (h : o.query .forwardingQuery [] = Res.throws' e) : forwardingQuery d o = Res.throws' e := by
  rw [forwardingQuery, h]; rfl

/-- [exec.fwd.env]/2: `forwarding_query(q)` never inspects `Q` when the query is well-formed. -/
theorem forwardingQuery_const (d : Ty → Bool) (o : Env) (h : o.ConstCorrect) :
    forwardingQuery d (Env.asConst o) = forwardingQuery d o := by
  rw [forwardingQuery, Env.asConst_query, ← h .forwardingQuery [], forwardingQuery]
  rfl

/-- The query object of a forwarding tag answers `forwarding_query` with `true`,
as stated for each query in [exec.get.allocator]/3, [exec.get.scheduler.allocator]/3,
[exec.get.stop.token]/3, [exec.get.domain]/3, [exec.get.scheduler]/3,
[exec.get.start.scheduler]/3, [exec.get.delegation.scheduler]/3,
[exec.get.compl.sched]/8, [exec.get.compl.domain]/4 and [exec.get.await.adapt]/3. -/
theorem forwardingQuery_queryObject (d : Ty → Bool) (t : QueryTag) :
    forwardingQuery d (queryObject t) = Res.pure (isForwardingTag t) :=
  forwardingQuery_of_bool d _ _ (queryObject_forwarding t)

theorem isForwardingTag_getAllocator : isForwardingTag .getAllocator = true := rfl

/-- `forwarding_query(get_allocator)` is `true`, whatever the type traits say. -/
example (d : Ty → Bool) : forwardingQuery d (queryObject .getAllocator) = Res.pure true := by
  rw [forwardingQuery_queryObject, isForwardingTag_getAllocator]

/-- The query tags whose query object is a forwarding query. -/
def forwardingTags : List QueryTag :=
  [.getAllocator, .getSchedulerAllocator, .getStopToken, .getDomain, .getScheduler, .getStartScheduler,
    .getDelegationScheduler, .getForwardProgressGuarantee, .getCompletionScheduler .setValue,
    .getCompletionScheduler .setError, .getCompletionScheduler .setStopped,
    .getCompletionDomain (some .setValue), .getCompletionDomain (some .setError),
    .getCompletionDomain (some .setStopped), .getCompletionDomain none, .getAwaitCompletionAdaptor]

theorem forwardingTags_all (t : QueryTag) : t ∈ forwardingTags ↔ isForwardingTag t = true := by
  cases t with
  | getCompletionScheduler t => cases t <;> decide
  | getCompletionDomain t =>
      cases t with
      | none => decide
      | some t => cases t <;> decide
  | user id => simp [forwardingTags, isForwardingTag]
  | _ => decide

/-! ## Values of queries -/

/-- The domain tag of a query result, when the result is a domain tag value. -/
def Value.asDomain : Value → Option DomainTag
  | .domain d => some d
  | _ => none

/-- The scheduler of a query result, when the result is a scheduler. -/
def Value.asScheduler : Value → Option Scheduler
  | .scheduler s => some s
  | _ => none

/-- The stop token of a query result, when the result is a stop token. -/
def Value.asStopToken : Value → Option StopToken
  | .stopToken t => some t
  | _ => none

/-- The queryable object denoted by a query result value: a scheduler value
denotes the scheduler as a queryable object; other values are not queryable in
this model. -/
def Value.asQueryable : Value → Option Env
  | .scheduler s => some (Scheduler.queryEnv s)
  | _ => none

/-- The type of a result value. -/
def Res.valueType (r : Res Value) : Option Ty := r.value?.map (·.typeOf)

/-! ## [exec.get.allocator]: `get_allocator` -/

/-- [exec.get.allocator]/2: `get_allocator(env)` is expression-equivalent to
`MANDATE-NOTHROW(AS-CONST(env).query(get_allocator))`. -/
def getAllocator (env : Env) : Res Value := mandateNoThrow ((Env.asConst env).query .getAllocator [])

/-- [exec.get.allocator]/2 Mandates: if well-formed, the result's type satisfies
`simple-allocator`; in the model, the result is an allocator value. -/
def SatisfiesSimpleAllocator (v : Value) : Prop := ∃ a, v = Value.allocator a

/-- An environment whose `get_allocator` query meets the mandate. -/
def AllocatorMandate (env : Env) : Prop :=
  ∀ v, (Env.asConst env).query .getAllocator [] = Res.pure v → SatisfiesSimpleAllocator v

theorem getAllocator_type (env : Env) (h : AllocatorMandate env) :
    ∀ v, getAllocator env = Res.pure v → SatisfiesSimpleAllocator v := fun v hv => h v hv

theorem getAllocator_constCorrect (env : Env) (h : env.ConstCorrect) : getAllocator env = env.query .getAllocator [] :=
  (h _ _).symm

/-- [exec.get.allocator]/3: `forwarding_query(get_allocator)` is `true`. -/
theorem forwardingQuery_getAllocator (d : Ty → Bool) : forwardingQuery d (queryObject .getAllocator) = Res.pure true :=
  forwardingQuery_queryObject d _

/-! ## [exec.get.scheduler.allocator]: `get_scheduler_allocator` -/

/-- [exec.get.scheduler.allocator]/2: `get_scheduler_allocator(env)` is
`MANDATE-NOTHROW(AS-CONST(env).query(get_scheduler_allocator))` if well-formed,
otherwise `get_allocator(env)`. -/
def getSchedulerAllocator (env : Env) : Res Value :=
  match (Env.asConst env).query .getSchedulerAllocator [] with
  | none => getAllocator env
  | r => r

@[simp] theorem getSchedulerAllocator_of_wellFormed (env : Env)
    (h : (Env.asConst env).query .getSchedulerAllocator [] ≠ Res.illFormed) :
    getSchedulerAllocator env = (Env.asConst env).query .getSchedulerAllocator [] := by
  simp only [getSchedulerAllocator]
  cases hq : (Env.asConst env).query .getSchedulerAllocator [] with
  | none => exact absurd hq h
  | some r => rfl

@[simp] theorem getSchedulerAllocator_of_illFormed (env : Env)
    (h : (Env.asConst env).query .getSchedulerAllocator [] = Res.illFormed) :
    getSchedulerAllocator env = getAllocator env := by
  simp only [getSchedulerAllocator]
  cases hq : (Env.asConst env).query .getSchedulerAllocator [] with
  | none => rfl
  | some r => exact absurd hq (fun hc => nomatch h.symm.trans hc)

/-- [exec.get.scheduler.allocator]/2 Mandates: a well-formed result satisfies `simple-allocator`. -/
def SchedulerAllocatorMandate (env : Env) : Prop :=
  (∀ v, (Env.asConst env).query .getSchedulerAllocator [] = Res.pure v → SatisfiesSimpleAllocator v) ∧
  AllocatorMandate env

theorem getSchedulerAllocator_type (env : Env) (h : SchedulerAllocatorMandate env) :
    ∀ v, getSchedulerAllocator env = Res.pure v → SatisfiesSimpleAllocator v := by
  cases hq : (Env.asConst env).query .getSchedulerAllocator [] with
  | none => intro v hv; rw [getSchedulerAllocator_of_illFormed env hq] at hv; exact h.2 v hv
  | some r =>
      intro v hv
      rw [getSchedulerAllocator_of_wellFormed env (fun hc => nomatch hq.symm.trans hc)] at hv
      exact h.1 v hv

/-- [exec.get.scheduler.allocator]/3: `forwarding_query(get_scheduler_allocator)` is `true`. -/
theorem forwardingQuery_getSchedulerAllocator (d : Ty → Bool) :
    forwardingQuery d (queryObject .getSchedulerAllocator) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.stop.token]: `get_stop_token` -/

/-- [exec.get.stop.token]/2: `get_stop_token(env)` is
`MANDATE-NOTHROW(AS-CONST(env).query(get_stop_token))` if well-formed, and
`never_stop_token{}` otherwise. -/
def getStopToken (env : Env) : Res Value :=
  match (Env.asConst env).query .getStopToken [] with
  | none => Res.pure (Value.stopToken neverStopToken)
  | r => r

@[simp] theorem getStopToken_of_illFormed (env : Env)
    (h : (Env.asConst env).query .getStopToken [] = Res.illFormed) :
    getStopToken env = Res.pure (Value.stopToken neverStopToken) := by
  simp only [getStopToken]
  cases hq : (Env.asConst env).query .getStopToken [] with
  | none => rfl
  | some r => exact absurd hq (fun hc => nomatch h.symm.trans hc)

@[simp] theorem getStopToken_of_wellFormed (env : Env)
    (h : (Env.asConst env).query .getStopToken [] ≠ Res.illFormed) :
    getStopToken env = (Env.asConst env).query .getStopToken [] := by
  simp only [getStopToken]
  cases hq : (Env.asConst env).query .getStopToken [] with
  | none => exact absurd hq h
  | some r => rfl

/-- The result of `get_stop_token` as a stop token, when well-formed. -/
def getStopToken? (env : Env) : Option StopToken := (getStopToken env).value? >>= (·.asStopToken)

@[simp] theorem getStopToken?_of_illFormed (env : Env)
    (h : (Env.asConst env).query .getStopToken [] = Res.illFormed) :
    getStopToken? env = some neverStopToken := by
  show ((getStopToken env).value? >>= fun v => v.asStopToken) = _
  rw [getStopToken_of_illFormed env h]
  rfl

/-- [exec.get.stop.token]/2 Mandates: a well-formed result satisfies `stoppable_token`. -/
def StopTokenMandate (env : Env) : Prop :=
  ∀ t, (Env.asConst env).query .getStopToken [] = Res.pure (Value.stopToken t) → t.stoppable = true

theorem getStopToken_stoppable (env : Env) (h : StopTokenMandate env) :
    ∀ t, getStopToken env = Res.pure (Value.stopToken t) →
      (Env.asConst env).query .getStopToken [] ≠ Res.illFormed → t.stoppable = true := by
  intro t hv hnf
  rw [getStopToken_of_wellFormed env hnf] at hv
  exact h t hv

/-- The fallback `never_stop_token{}` is not stoppable, so the mandate of [exec.get.stop.token]/2
is vacuous there: no stoppable token can result from an ill-formed query. -/
theorem getStopToken_fallback_notStoppable (env : Env)
    (h : (Env.asConst env).query .getStopToken [] = Res.illFormed) :
    getStopToken? env = some neverStopToken ∧ neverStopToken.stoppable = false := by
  rw [getStopToken?_of_illFormed env h]
  exact ⟨rfl, rfl⟩

/-- [exec.get.stop.token]/3: `forwarding_query(get_stop_token)` is `true`. -/
theorem forwardingQuery_getStopToken (d : Ty → Bool) :
    forwardingQuery d (queryObject .getStopToken) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.env]: `execution::get_env` -/

/-- [exec.get.env]/1: `execution::get_env(o)` is `MANDATE-NOTHROW(AS-CONST(o).get_env())` if
well-formed, and `env<>{}` otherwise. -/
def getEnv (o : Env) : Res Env :=
  match (Env.asConst o).memberGetEnv with
  | some e => Res.pure e
  | none => Res.pure Env.empty

@[simp] theorem getEnv_of_member (o : Env) (e : Env) (h : (Env.asConst o).memberGetEnv = some e) :
    getEnv o = Res.pure e := by simp [getEnv, h]

@[simp] theorem getEnv_of_noMember (o : Env) (h : (Env.asConst o).memberGetEnv = none) :
    getEnv o = Res.pure Env.empty := by simp [getEnv, h]

theorem getEnv_getEnv (o : Env) : (getEnv o).exitsWithException = false := by
  simp only [getEnv]
  cases (Env.asConst o).memberGetEnv <;> rfl

/-- The sender as a queryable object whose `get_env()` is its attributes ([exec.get.env]/3 note). -/
def Sender.queryable (s : Sender) : Env := { s.attrs with memberGetEnv := some s.attrs }

theorem getEnv_sender (s : Sender) : getEnv s.queryable = Res.pure s.attrs :=
  getEnv_of_member _ _ rfl

/-- The receiver as a queryable object whose `get_env()` is its environment ([exec.get.env]/3 note). -/
def Receiver.queryable (r : Receiver) : Env := { r.env with memberGetEnv := some r.env }

theorem getEnv_receiver (r : Receiver) : getEnv r.queryable = Res.pure r.env :=
  getEnv_of_member _ _ rfl

/-- [exec.get.env]/2: the value of `get_env(o)` is valid while `o` is valid. -/
def GetEnvValidWhile (objValid : Env → Nat → Bool) (envValid : Env → Nat → Bool) (o : Env) : Prop :=
  ∀ e, getEnv o = Res.pure e → ∀ n, objValid o n = true → envValid e n = true

/-- An object whose member `get_env()` returns an environment that lives as long
as the object satisfies [exec.get.env]/2. -/
theorem getEnvValidWhile_of_member (objValid : Env → Nat → Bool) (envValid : Env → Nat → Bool) (o : Env)
    (h : ∀ e n, (Env.asConst o).memberGetEnv = some e → objValid o n = true → envValid e n = true)
    (hempty : ∀ n, envValid Env.empty n = true) :
    GetEnvValidWhile objValid envValid o := by
  cases hm : (Env.asConst o).memberGetEnv with
  | some e => intro e' hv n ho; rw [getEnv_of_member _ _ hm] at hv; cases hv; exact h e n hm ho
  | none => intro e' hv n _; rw [getEnv_of_noMember _ hm] at hv; cases hv; exact hempty n

/-! ## Completion scheduler and domain of query results -/

/-- `TRY-QUERY(q, tag, envs...)` for a query result value `q` that denotes a
queryable object; ill-formed when `q` does not denote a queryable object. -/
def tryQueryValue (q : Res Value) (tag : QueryTag) (envs : List Env) : Res Value :=
  Res.bind q (fun v => match v.asQueryable with
    | some o => tryQueryEnvs o tag envs
    | none => Res.illFormed)

@[simp] theorem tryQueryValue_of_illFormed (tag : QueryTag) (envs : List Env) :
    tryQueryValue Res.illFormed tag envs = Res.illFormed := by
  simp only [tryQueryValue, Res.bind]
  rfl

theorem tryQueryValue_of_throws (q : Res Value) (tag : QueryTag) (envs : List Env) (e : Exception)
    (h : q = Res.throws' e) : tryQueryValue q tag envs = Res.throws' e := by
  simp only [tryQueryValue, h, Res.bind]
  rfl

/-- [exec.get.compl.sched]/4: `RECURSE-QUERY(sch1, envs...)` is `sch1` if
`sch2 = TRY-QUERY(sch1, get_completion_scheduler<set_value_t>, envs...)` is
ill-formed or has the same type as `sch1` and compares equal to it, and is
`RECURSE-QUERY(sch2, envs...)` otherwise. The recursion is bounded by `fuel`. -/
def recurseQuery (fuel : Nat) (tag : CompletionTag) (sch1 : Res Value) (envs : List Env) : Res Value :=
  match fuel with
  | 0 => sch1
  | fuel + 1 =>
      let sch2 := tryQueryValue sch1 (.getCompletionScheduler tag) envs
      if !sch2.wellFormed ||
          ((sch1.value?.map (·.typeOf)) == (sch2.value?.map (·.typeOf)) && sch1 == sch2) then
        sch1
      else recurseQuery fuel tag sch2 envs

@[simp] theorem recurseQuery_zero (tag : CompletionTag) (sch1 : Res Value) (envs : List Env) :
    recurseQuery 0 tag sch1 envs = sch1 := rfl

/-- A non-queryable value cannot be queried: `TRY-QUERY` on it is ill-formed. -/
theorem tryQueryValue_of_notQueryable (tag : QueryTag) (envs : List Env) (v : Value) (h : v.asQueryable = none) :
    tryQueryValue (Res.pure v) tag envs = Res.illFormed := by
  simp only [tryQueryValue, Res.pure, Res.bind, h]

/-- `TRY-QUERY` on a scheduler value queries the scheduler's queryable object. -/
theorem tryQueryValue_of_scheduler (tag : QueryTag) (envs : List Env) (s : Scheduler) :
    tryQueryValue (Res.pure (Value.scheduler s)) tag envs = tryQueryEnvs (Scheduler.queryEnv s) tag envs := rfl

/-- A scheduler's queryable object answers only `get_domain` and `get_forward_progress_guarantee`. -/
theorem tryQueryEnvs_queryEnv (s : Scheduler) (tag : QueryTag) (envs : List Env)
    (h1 : tag ≠ QueryTag.getDomain) (h2 : tag ≠ QueryTag.getForwardProgressGuarantee) :
    tryQueryEnvs (Scheduler.queryEnv s) tag envs = Res.illFormed := by
  simp [tryQueryEnvs, envArgs, tryQuery, Env.asConst, Scheduler.queryEnv, Res.illFormed]

/-- A non-scheduler value ends the recursion: it cannot be queried further. -/
theorem recurseQuery_of_notQueryable (fuel : Nat) (tag : CompletionTag) (v : Value) (envs : List Env)
    (h : v.asQueryable = none) : recurseQuery (fuel + 1) tag (Res.pure v) envs = Res.pure v := by
  have h1 := tryQueryValue_of_notQueryable (.getCompletionScheduler tag) envs v h
  simp only [recurseQuery, h1]
  have hw : (Res.illFormed : Res Value).wellFormed = false := rfl
  rw [hw]
  simp [Res.value?]

/-- An ill-formed `sch1` ends the recursion (the enclosing expression is ill-formed). -/
theorem recurseQuery_of_illFormed (fuel : Nat) (tag : CompletionTag) (envs : List Env) :
    recurseQuery fuel tag Res.illFormed envs = Res.illFormed := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      simp only [recurseQuery, tryQueryValue_of_illFormed]
      have hw : (Res.illFormed : Res Value).wellFormed = false := rfl
      rw [hw]
      split
      · rfl
      · exact ih

/-- [exec.get.compl.sched]/5: `get_completion_scheduler<tag>(q, envs...)` is
`MANDATE-NOTHROW(RECURSE-QUERY(TRY-QUERY(q, get_completion_scheduler<tag>, envs...), envs...))`
if well-formed; otherwise `auto(q)` if `q` is a scheduler and `envs` is not empty;
otherwise ill-formed. (The tag is one of the three completion tags by construction.) -/
def getCompletionScheduler (tag : CompletionTag) (q : Res Value) (envs : List Env) : Res Value :=
  if (recurseQuery 4 tag (tryQueryValue q (.getCompletionScheduler tag) envs) envs).wellFormed then
    recurseQuery 4 tag (tryQueryValue q (.getCompletionScheduler tag) envs) envs
  else match q.value? >>= (·.asScheduler) with
    | some _ => if envs.isEmpty then Res.illFormed else q
    | none => Res.illFormed

@[simp] theorem Res.asScheduler?_illFormed : ((Res.illFormed : Res Value).value? >>= (·.asScheduler)) = none := rfl

/-- [exec.get.compl.sched]/5: `get_completion_scheduler` is ill-formed for an ill-formed `q`. -/
@[simp] theorem getCompletionScheduler_of_illFormed (tag : CompletionTag) (envs : List Env) :
    getCompletionScheduler tag Res.illFormed envs = Res.illFormed := by
  simp only [getCompletionScheduler, tryQueryValue_of_illFormed, recurseQuery_of_illFormed, Res.asScheduler?_illFormed]
  have hw : (Res.illFormed : Res Value).wellFormed = false := rfl
  rw [hw]
  simp

/-- [exec.get.compl.sched]/5: for a scheduler `q` with a non-empty pack `envs...` whose
attributes answer no completion scheduler query, the result is `q` itself. -/
theorem getCompletionScheduler_of_scheduler (tag : CompletionTag) (s : Scheduler) (envs : List Env)
    (h : ∀ o, (Value.scheduler s).asQueryable = some o → tryQueryValue (Res.pure (Value.scheduler s)) (.getCompletionScheduler tag) envs = Res.illFormed)
    (hne : envs ≠ []) : getCompletionScheduler tag (Res.pure (Value.scheduler s)) envs = Res.pure (Value.scheduler s) := by
  have h1 : tryQueryValue (Res.pure (Value.scheduler s)) (.getCompletionScheduler tag) envs = Res.illFormed :=
    h _ rfl
  simp only [getCompletionScheduler, h1, recurseQuery_of_illFormed]
  have hw : (Res.illFormed : Res Value).wellFormed = false := rfl
  rw [hw]
  have hp : ((Res.pure (Value.scheduler s)).value? >>= (·.asScheduler)) = some s := rfl
  have hf : (if envs.isEmpty then Res.illFormed else Res.pure (Value.scheduler s)) =
      Res.pure (Value.scheduler s) := by rw [ite_eq_right (by simpa using hne)]
  simp only [hp]
  show (if envs.isEmpty = true then Res.illFormed else Res.pure (Value.scheduler s)) = _
  exact hf

/-- [exec.get.compl.sched]/5 Mandates: a well-formed result satisfies `scheduler`. -/
def CompletionSchedulerMandate (tag : CompletionTag) (q : Res Value) (envs : List Env) : Prop :=
  ∀ v, getCompletionScheduler tag q envs = Res.pure v → ∃ s, v = Value.scheduler s

/-- [exec.get.compl.sched]/6: it is ill-formed for a sender to answer a completion
scheduler query for a tag of which it has no completion signatures. -/
def Sender.completionSchedulerConsistent (s : Sender) (envs : List Env) : Prop :=
  ∀ tag : CompletionTag, ∀ cs, (s.sigs Env.empty).value? = some cs → cs.countOf tag = 0 →
    getCompletionScheduler tag (tryQueryValue (Res.pure (Value.other s.attrs.ty)) (.getCompletionScheduler tag) envs) envs = Res.illFormed

/-! ## [exec.get.compl.domain]: `execution::get_completion_domain` -/

/-- The result of a completion-domain query when it is a domain tag value. -/
def Res.asDomain (r : Res Value) : Res DomainTag :=
  Res.bind r (fun v => match v.asDomain with
    | some d => Res.pure d
    | none => Res.illFormed)

@[simp] theorem Res.asDomain_illFormed : (Res.illFormed : Res Value).asDomain = Res.illFormed := rfl

@[simp] theorem Res.wellFormed_illFormed {α : Type} : (Res.illFormed : Res α).wellFormed = false := rfl

@[simp] theorem Res.value?_illFormed {α : Type} : (Res.illFormed : Res α).value? = none := rfl

/-- [exec.get.compl.domain]/2: `get_completion_domain<tag>(attrs, envs...)` is
`MANDATE-NOTHROW(D())` where `D` is the type of the first well-formed expression among:
`TRY-QUERY(attrs, get_completion_domain<tag>, envs...)`; for the `void` tag,
`get_completion_domain<set_value_t>(attrs, envs...)`;
`TRY-QUERY(get_completion_scheduler<tag>(attrs, envs...), get_completion_domain<set_value_t>, envs...)`;
`default_domain` when `attrs` is a scheduler and `envs` is not empty; otherwise ill-formed. -/
def getCompletionDomain (tag : Option CompletionTag) (attrs : Res Value) (envs : List Env) : Res DomainTag :=
  match tag, attrs, envs with
  | none, attrs, envs =>
      if ((tryQueryValue attrs (.getCompletionDomain none) envs).asDomain).wellFormed then
        (tryQueryValue attrs (.getCompletionDomain none) envs).asDomain
      else getCompletionDomain (some .setValue) attrs envs
  | some t, attrs, envs =>
      if ((tryQueryValue attrs (.getCompletionDomain (some t)) envs).asDomain).wellFormed then
        (tryQueryValue attrs (.getCompletionDomain (some t)) envs).asDomain
      else if ((tryQueryValue (getCompletionScheduler t attrs envs) (.getCompletionDomain (some .setValue)) envs).asDomain).wellFormed then
        (tryQueryValue (getCompletionScheduler t attrs envs) (.getCompletionDomain (some .setValue)) envs).asDomain
      else match attrs.value? >>= (·.asScheduler) with
        | some _ => if envs.isEmpty then Res.illFormed else Res.pure DomainTag.defaultDomain
        | none => Res.illFormed
termination_by (match tag with | none => 1 | some _ => 0)
decreasing_by all_goals simp_wf

/-- [exec.get.compl.domain]/2: ill-formed when `attrs` is. -/
theorem getCompletionDomain_of_illFormed_some (t : CompletionTag) (envs : List Env) :
    getCompletionDomain (some t) Res.illFormed envs = Res.illFormed := by
  simp only [getCompletionDomain, tryQueryValue_of_illFormed, Res.asDomain_illFormed, Res.wellFormed_illFormed,
    getCompletionScheduler_of_illFormed, Res.asScheduler?_illFormed, Bool.false_eq_true, ite_false]

/-- [exec.get.compl.domain]/2: ill-formed when `attrs` is. -/
theorem getCompletionDomain_of_illFormed (tag : Option CompletionTag) (envs : List Env) :
    getCompletionDomain tag Res.illFormed envs = Res.illFormed := by
  cases tag with
  | some t => exact getCompletionDomain_of_illFormed_some t envs
  | none =>
      simp only [getCompletionDomain, tryQueryValue_of_illFormed, Res.asDomain_illFormed, Res.wellFormed_illFormed,
        getCompletionScheduler_of_illFormed, Res.asScheduler?_illFormed, Bool.false_eq_true, ite_false]

/-- [exec.get.compl.domain]/2: a scheduler answers with `default_domain` when queried with a
non-empty pack of environments and neither it nor its completion scheduler answer the query. -/
theorem getCompletionDomain_of_scheduler (t : Option CompletionTag) (s : Scheduler) (envs : List Env)
    (hne : envs ≠ [])
    (h1 : (tryQueryValue (Res.pure (Value.scheduler s)) (.getCompletionDomain t) envs).asDomain = Res.illFormed)
    (h3 : ∀ t', (tryQueryValue (getCompletionScheduler t' (Res.pure (Value.scheduler s)) envs)
      (.getCompletionDomain (some .setValue)) envs).asDomain = Res.illFormed) :
    getCompletionDomain t (Res.pure (Value.scheduler s)) envs = Res.pure DomainTag.defaultDomain := by
  have hp : ((Res.pure (Value.scheduler s)).value? >>= (·.asScheduler)) = some s := rfl
  have hf : (if envs.isEmpty = true then Res.illFormed else Res.pure DomainTag.defaultDomain) =
      Res.pure DomainTag.defaultDomain := by rw [ite_eq_right (by simpa using hne)]
  cases t with
  | some t =>
      simp only [getCompletionDomain, h1, Res.wellFormed_illFormed, h3 t, Res.wellFormed_illFormed, hp]
      exact hf
  | none =>
      simp only [getCompletionDomain, h1, Res.wellFormed_illFormed, h3 .setValue, Res.wellFormed_illFormed, hp]
      exact hf

/-- [exec.get.compl.domain]/2 Mandates: a well-formed result is a domain tag value. -/
def CompletionDomainMandate (tag : Option CompletionTag) (attrs : Res Value) (envs : List Env) : Prop :=
  ∀ d, getCompletionDomain tag attrs envs = Res.pure d

/-- [exec.get.compl.domain]/3: it is ill-formed for a sender to answer a completion domain
query for a tag of which it has no completion signatures. -/
def Sender.completionDomainConsistent (s : Sender) (envs : List Env) : Prop :=
  ∀ tag : CompletionTag, ∀ cs, (s.sigs Env.empty).value? = some cs → cs.countOf tag = 0 →
    getCompletionDomain (some tag)
      (tryQueryValue (Res.pure (Value.other s.attrs.ty)) (.getCompletionDomain (some tag)) envs) envs = Res.illFormed

/-- [exec.get.compl.domain]/4: a completion with tag `tag` of an operation created by
connecting `sndr` with `rcvr` happens on an agent whose resource has domain tag `D`,
where `D` is the completion domain of the sender's attributes; otherwise the behavior
is undefined. -/
def CompletionOnDomain (resourceDomain : Resource → DomainTag) (agent : Resource) (tag : CompletionTag)
    (attrs : Res Value) (envs : List Env) : Prop :=
  ∀ d, getCompletionDomain (some tag) attrs envs = Res.pure d →
    resourceDomain agent = d

/-- The behavior of an operation that completes off its completion domain is undefined. -/
theorem completionOnDomain_of_offDomain (resourceDomain : Resource → DomainTag) (agent : Resource)
    (tag : CompletionTag) (attrs : Res Value) (envs : List Env) (d : DomainTag)
    (h : getCompletionDomain (some tag) attrs envs = Res.pure d)
    (hoff : resourceDomain agent ≠ d) :
    ¬ CompletionOnDomain resourceDomain agent tag attrs envs := by
  intro hc
  exact hoff (hc d h)

/-- [exec.get.compl.domain]/4: a sender whose attributes report no completion domain for a tag
places no constraint on where completions of that tag may happen. -/
theorem completionOnDomain_of_illFormed (resourceDomain : Resource → DomainTag) (_agent : Resource)
    (tag : CompletionTag) (attrs : Res Value) (envs : List Env)
    (h : getCompletionDomain (some tag) attrs envs = Res.illFormed) :
    CompletionOnDomain resourceDomain rec tag attrs envs := by
  intro d hd
  rw [h] at hd
  cases hd

/-- [exec.get.compl.domain]/4: `forwarding_query(get_completion_domain<tag>)` is `true`. -/
theorem forwardingQuery_getCompletionDomain (d : Ty → Bool) (t : Option CompletionTag) :
    forwardingQuery d (queryObject (.getCompletionDomain t)) = Res.pure true := by
  rw [forwardingQuery_queryObject]
  cases t <;> rfl

/-! ## [exec.get.compl.sched]/6–/8: consistency, execution resource, forwarding -/

/-- [exec.get.compl.sched]/7: a completion operation of disposition `d` evaluated on an
execution agent is required to happen on an agent belonging to the execution resource of
the operation's completion scheduler for `d`; otherwise the behavior is undefined. -/
def CompletionOnScheduler (agent : Resource) (cs : Disposition → List Scheduler) (d : Disposition) : Prop :=
  agent ∈ (cs d).map (·.resource)

/-- The behavior class of a completion of disposition `d` evaluated on `agent` ([exec.get.compl.sched]/7). -/
def CompletionBehavior (agent : Resource) (cs : Disposition → List Scheduler) (d : Disposition) : BehaviorClass :=
  if agent ∈ (cs d).map (·.resource) then BehaviorClass.defined else BehaviorClass.undefined

/-- Completing off every completion scheduler's resource has undefined behavior. -/
theorem completionBehavior_undefined_of_off (agent : Resource) (cs : Disposition → List Scheduler)
    (d : Disposition) (h : ¬ CompletionOnScheduler agent cs d) :
    CompletionBehavior agent cs d = BehaviorClass.undefined := by
  simp only [CompletionBehavior]
  unfold CompletionOnScheduler at h
  simp only [h, ite_false]

/-- Completing on a completion scheduler's resource has defined behavior. -/
theorem completionBehavior_defined_of_mem (agent : Resource) (cs : Disposition → List Scheduler)
    (d : Disposition) (h : CompletionOnScheduler agent cs d) :
    CompletionBehavior agent cs d = BehaviorClass.defined := by
  simp only [CompletionBehavior]
  unfold CompletionOnScheduler at h
  simp only [h, ite_true]

/-- A completion scheduler `sch` of disposition `d` makes every agent of `sch`'s resource a
permitted place of completion. -/
theorem completionOnScheduler_of_mem (agent : Resource) (cs : Disposition → List Scheduler) (d : Disposition)
    (sch : Scheduler) (hsch : sch ∈ cs d) (hres : agent = sch.resource) : CompletionOnScheduler agent cs d := by
  unfold CompletionOnScheduler
  rw [List.mem_map]
  exact ⟨sch, hsch, hres.symm⟩

/-- [exec.get.compl.sched]/8: `forwarding_query(get_completion_scheduler<tag>)` is `true`. -/
theorem forwardingQuery_getCompletionScheduler (d : Ty → Bool) (t : CompletionTag) :
    forwardingQuery d (queryObject (.getCompletionScheduler t)) = Res.pure true := by
  rw [forwardingQuery_queryObject]
  cases t <;> rfl

/-- [exec.get.compl.sched]/5 Mandates: when `q` is a scheduler and `envs` is not empty, the
result is a scheduler value. -/
def SchedulerMandate (q : Res Value) (envs : List Env) (tag : CompletionTag) : Prop :=
  ∀ v, getCompletionScheduler tag q envs = Res.pure v → ∃ s, v = Value.scheduler s

/-- A scheduler's queryable object answers no completion scheduler query, so the recursion of
`RECURSE-QUERY` stops immediately. -/
theorem recurseQuery_of_scheduler (fuel : Nat) (tag : CompletionTag) (s : Scheduler) (envs : List Env) :
    recurseQuery fuel tag (Res.pure (Value.scheduler s)) envs = Res.pure (Value.scheduler s) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      have h1 := tryQueryEnvs_queryEnv s (.getCompletionScheduler tag) envs (by simp) (by simp)
      simp only [recurseQuery, tryQueryValue_of_scheduler, h1]
      have hw : (Res.illFormed : Res Value).wellFormed = false := rfl
      rw [hw]
      simp

theorem schedulerMandate_of_scheduler (tag : CompletionTag) (s : Scheduler) (envs : List Env) :
    SchedulerMandate (Res.pure (Value.scheduler s)) envs tag := by
  intro v hv
  simp only [getCompletionScheduler, tryQueryValue_of_scheduler] at hv
  simp only [tryQueryEnvs_queryEnv s (.getCompletionScheduler tag) envs (by simp) (by simp)] at hv
  rw [recurseQuery_of_illFormed] at hv
  have hw : ((Res.illFormed : Res Value)).wellFormed = false := rfl
  rw [hw] at hv
  simp only [Bool.false_eq_true, ite_false] at hv
  rw [show ((Res.pure (Value.scheduler s)).value? >>= (·.asScheduler)) = some s from rfl,
    show (match some s with
      | some val => if envs.isEmpty = true then Res.illFormed else Res.pure (Value.scheduler s)
      | none => Res.illFormed) =
      (if envs.isEmpty = true then Res.illFormed else Res.pure (Value.scheduler s)) from rfl] at hv
  by_cases he : envs.isEmpty = true
  · simp only [he, ite_true] at hv
    cases hv
  · simp only [Bool.not_eq_true] at he
    simp only [he, Bool.false_eq_true, ite_false] at hv
    simp only [Res.pure, Option.some.injEq, Except.ok.injEq] at hv
    exact ⟨s, hv.symm⟩

theorem schedulerMandate_of_illFormed (tag : CompletionTag) (envs : List Env) :
    SchedulerMandate Res.illFormed envs tag := by
  intro v hv
  rw [getCompletionScheduler_of_illFormed] at hv
  cases hv

/-! ## [exec.get.scheduler]: `execution::get_scheduler` -/

/-- `MANDATE-NOTHROW(AS-CONST(env).query(get_scheduler))`: the scheduler the environment
provides, before completion-scheduler lookup. -/
def getSchedulerRaw (env : Env) : Res Value := mandateNoThrow ((Env.asConst env).query .getScheduler [])

/-- [exec.get.scheduler]/2: `get_scheduler(env)` is expression-equivalent to
`get_completion_scheduler<set_value_t>(MANDATE-NOTHROW(AS-CONST(env).query(get_scheduler)),
HIDE-SCHED(env))`. -/
def getScheduler (env : Env) : Res Value :=
  getCompletionScheduler .setValue (getSchedulerRaw env) [hideSched env]

/-- [exec.get.scheduler]/2 Mandates: a well-formed result satisfies `scheduler`. -/
theorem getScheduler_of_schedulerRaw (env : Env) (s : Scheduler)
    (h : getSchedulerRaw env = Res.pure (Value.scheduler s)) :
    SchedulerMandate (getSchedulerRaw env) [hideSched env] .setValue := by
  rw [h]
  exact schedulerMandate_of_scheduler _ s _

theorem getScheduler_of_scheduler (env : Env) (s : Scheduler)
    (h : getSchedulerRaw env = Res.pure (Value.scheduler s)) :
    getScheduler env = Res.pure (Value.scheduler s) := by
  rw [getScheduler, h]
  refine getCompletionScheduler_of_scheduler .setValue s [hideSched env] (fun _ _ =>
    (tryQueryValue_of_scheduler _ [hideSched env] s).trans
      (tryQueryEnvs_queryEnv s (.getCompletionScheduler .setValue) [hideSched env] (by simp) (by simp))) (by simp)

/-- [exec.get.scheduler]/3: `forwarding_query(get_scheduler)` is `true`. -/
theorem forwardingQuery_getScheduler (d : Ty → Bool) :
    forwardingQuery d (queryObject .getScheduler) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.domain]: `execution::get_domain` -/

/-- The second candidate for `get_domain(env)`: the completion domain of the scheduler
provided by the environment, queried with `HIDE-SCHED(env)`. -/
def getDomainViaScheduler (env : Env) : Res DomainTag :=
  match (getSchedulerRaw env).value? >>= (·.asScheduler) with
  | some s => getCompletionDomain (some .setValue) (Res.pure (Value.scheduler s)) [hideSched env]
  | none => Res.illFormed

/-- [exec.get.domain]/2: `get_domain(env)` is `MANDATE-NOTHROW(D())` where `D` is the type of
the first well-formed expression among `AS-CONST(env).query(get_domain)`,
`get_completion_domain<set_value_t>(get_scheduler(env), HIDE-SCHED(env))` and `default_domain()`. -/
def getDomain (env : Env) : Res DomainTag :=
  if ((Env.asConst env).query .getDomain []).asDomain.wellFormed then
    ((Env.asConst env).query .getDomain []).asDomain
  else if (getDomainViaScheduler env).wellFormed then getDomainViaScheduler env
  else Res.pure DomainTag.defaultDomain

@[simp] theorem getDomain_of_query (env : Env) (d : DomainTag)
    (h : (Env.asConst env).query .getDomain [] = Res.pure (Value.domain d)) :
    getDomain env = Res.pure d := by
  simp only [getDomain, h, Res.asDomain, Res.pure, Res.bind, Value.asDomain]
  rfl

/-- An environment that answers neither `get_domain` nor `get_scheduler` yields `default_domain`. -/
theorem getDomain_of_noQueries (env : Env)
    (h1 : (Env.asConst env).query .getDomain [] = Res.illFormed)
    (h2 : getSchedulerRaw env = Res.illFormed) : getDomain env = Res.pure DomainTag.defaultDomain := by
  rw [Env.asConst_query] at h1
  simp [getDomain, getDomainViaScheduler, h1, h2, Res.asDomain, Res.value?, Value.asScheduler, Option.bind,
    Res.bind, Res.wellFormed, Res.illFormed]

/-- A scheduler's queryable object answers no completion domain query, so querying its
completion domain with a non-empty pack of environments yields `default_domain`. -/
theorem getCompletionDomain_of_scheduler_default (envs : List Env) (s : Scheduler) (hne : envs ≠ []) :
    getCompletionDomain (some .setValue) (Res.pure (Value.scheduler s)) envs = Res.pure DomainTag.defaultDomain := by
  have hne' : ¬(envs.isEmpty = true) := by simpa using hne
  have hr : ∀ t', getCompletionScheduler t' (Res.pure (Value.scheduler s)) envs = Res.pure (Value.scheduler s) :=
    fun t' => getCompletionScheduler_of_scheduler t' s envs (fun _ _ =>
      (tryQueryValue_of_scheduler _ envs s).trans
        (tryQueryEnvs_queryEnv s (.getCompletionScheduler t') envs (by simp) (by simp)))
      (fun h => hne' (by simpa using h))
  refine getCompletionDomain_of_scheduler _ s envs hne (by
    rw [tryQueryValue_of_scheduler _ _ s]
    show ((tryQueryValue (Res.pure (Value.scheduler s)) (.getCompletionDomain (some .setValue)) envs).asDomain = _)
    rw [tryQueryValue_of_scheduler _ _ s, tryQueryEnvs_queryEnv s _ _ (by simp) (by simp), Res.asDomain_illFormed]) (fun t' => by
    rw [hr t', tryQueryValue_of_scheduler _ _ s]
    show Res.asDomain (tryQueryEnvs (Scheduler.queryEnv s) _ _) = _
    rw [tryQueryEnvs_queryEnv s (.getCompletionDomain (some .setValue)) envs (by simp) (by simp)]
    rfl)

/-- An environment providing a scheduler `s` yields the scheduler's completion domain, which
for a non-empty pack of environments and a scheduler answering no query is `default_domain`. -/
theorem getDomain_of_scheduler (env : Env) (s : Scheduler)
    (h1 : (Env.asConst env).query .getDomain [] = Res.illFormed)
    (h2 : getSchedulerRaw env = Res.pure (Value.scheduler s)) :
    getDomain env = Res.pure DomainTag.defaultDomain := by
  have hv : getDomainViaScheduler env = Res.pure DomainTag.defaultDomain := by
    simp only [getDomainViaScheduler, h2, Res.pure, Res.value?, Value.asScheduler]
    exact getCompletionDomain_of_scheduler_default _ s (by simp)
  simp only [getDomain, h1, Res.asDomain_illFormed, Res.wellFormed_illFormed, Bool.false_eq_true, ite_false]
  have hw : (Res.pure DomainTag.defaultDomain : Res DomainTag).wellFormed = true := rfl
  rw [hv, hw]
  simp only [ite_true]

/-- [exec.get.domain]/3: `forwarding_query(get_domain)` is `true`. -/
theorem forwardingQuery_getDomain (d : Ty → Bool) :
    forwardingQuery d (queryObject .getDomain) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.start.scheduler]: `execution::get_start_scheduler` -/

/-- [exec.get.start.scheduler]/2: `get_start_scheduler(env)` is
`MANDATE-NOTHROW(AS-CONST(env).query(get_start_scheduler))`. -/
def getStartScheduler (env : Env) : Res Value :=
  mandateNoThrow ((Env.asConst env).query .getStartScheduler [])

/-- [exec.get.start.scheduler]/2 Mandates: a well-formed result satisfies `scheduler`. -/
def StartSchedulerMandate (env : Env) : Prop :=
  ∀ v, getStartScheduler env = Res.pure v → ∃ s, v = Value.scheduler s

/-- [exec.get.start.scheduler]/4: an operation state that is started is started on an execution
agent associated with the scheduler `get_start_scheduler(get_env(rcvr))`. -/
def StartedOnScheduler (op : OperationState) (sch : Scheduler) : Prop :=
  ∀ res, op.startResource? = some res → res = sch.resource

/-- An operation state started on `sch`'s resource satisfies the requirement for `sch`. -/
theorem startedOnScheduler_of_resource (op : OperationState) (sch : Scheduler)
    (h : op.startResource? = some sch.resource) : StartedOnScheduler op sch := by
  intro res hres
  rw [h] at hres
  cases hres
  rfl

/-- [exec.get.start.scheduler]/3: `forwarding_query(get_start_scheduler)` is `true`. -/
theorem forwardingQuery_getStartScheduler (d : Ty → Bool) :
    forwardingQuery d (queryObject .getStartScheduler) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.delegation.scheduler]: `execution::get_delegation_scheduler` -/

/-- [exec.get.delegation.scheduler]/2: `get_delegation_scheduler(env)` is
`MANDATE-NOTHROW(AS-CONST(env).query(get_delegation_scheduler))`. -/
def getDelegationScheduler (env : Env) : Res Value :=
  mandateNoThrow ((Env.asConst env).query .getDelegationScheduler [])

/-- [exec.get.delegation.scheduler]/2 Mandates: a well-formed result satisfies `scheduler`. -/
def DelegationSchedulerMandate (env : Env) : Prop :=
  ∀ v, getDelegationScheduler env = Res.pure v → ∃ s, v = Value.scheduler s

/-- [exec.get.delegation.scheduler]/3: `forwarding_query(get_delegation_scheduler)` is `true`. -/
theorem forwardingQuery_getDelegationScheduler (d : Ty → Bool) :
    forwardingQuery d (queryObject .getDelegationScheduler) = Res.pure true := forwardingQuery_queryObject d _

/-! ## [exec.get.fwd.progress]: `execution::get_forward_progress_guarantee` -/

/-- [exec.get.fwd.progress]/2: if `sch` does not satisfy `scheduler`, the expression is
ill-formed; otherwise it is `MANDATE-NOTHROW(AS-CONST(sch).query(get_forward_progress_guarantee))`. -/
def getForwardProgressGuarantee (sch : Env) : Res Value :=
  if sch.scheduler? = none then Res.illFormed
  else mandateNoThrow ((Env.asConst sch).query .getForwardProgressGuarantee [])

@[simp] theorem getForwardProgressGuarantee_of_notScheduler (sch : Env) (h : sch.scheduler? = none) :
    getForwardProgressGuarantee sch = Res.illFormed := by simp [getForwardProgressGuarantee, h]

@[simp] theorem getForwardProgressGuarantee_of_schedulerEnv (s : Scheduler) :
    getForwardProgressGuarantee (Scheduler.queryEnv s) = Res.pure (Value.progress s.progress) := by
  simp only [getForwardProgressGuarantee, Scheduler.queryEnv_scheduler, Option.some_ne_none, ite_false]
  simp [Env.asConst, Scheduler.queryEnv]

/-- [exec.get.fwd.progress]/2 Mandates: the type of the result is `forward_progress_guarantee`. -/
def ProgressGuaranteeMandate (sch : Env) : Prop :=
  ∀ v, getForwardProgressGuarantee sch = Res.pure v → ∃ g, v = Value.progress g

/-- [exec.get.fwd.progress]/4: the forward progress guarantee that an execution resource
provides to each of its agents, which must be at least the guarantee reported by its schedulers. -/
structure ProgressProvided (resourceProvides : Resource → ForwardProgressGuarantee → Bool) : Prop where
  /-- the concurrent guarantee implies the parallel guarantee -/
  concurrent_implies_parallel : ∀ r, resourceProvides r .concurrent = true → resourceProvides r .parallel = true
  /-- the parallel guarantee implies the weakly parallel guarantee -/
  parallel_implies_weaklyParallel : ∀ r, resourceProvides r .parallel = true → resourceProvides r .weaklyParallel = true

/-- The guarantee reported by a scheduler is provided by its resource ([exec.get.fwd.progress]/4). -/
def Scheduler.ProgressCorrect (resourceProvides : Resource → ForwardProgressGuarantee → Bool) (s : Scheduler) : Prop :=
  ∀ g, (Scheduler.queryEnv s).query .getForwardProgressGuarantee [] = Res.pure (Value.progress g) →
    resourceProvides s.resource g = true

/-- A scheduler reporting `concurrent` provides at least `parallel` and `weakly_parallel`. -/
theorem Scheduler.progressCorrect_concurrent (resourceProvides : Resource → ForwardProgressGuarantee → Bool)
    (hp : ProgressProvided resourceProvides) (s : Scheduler)
    (h : s.ProgressCorrect resourceProvides) (hc : s.progress = .concurrent) :
    resourceProvides s.resource .parallel = true ∧ resourceProvides s.resource .weaklyParallel = true := by
  refine ⟨hp.concurrent_implies_parallel _ ?_, ?_⟩
  · rw [← hc]; exact h _ (by simp [Scheduler.queryEnv])
  · exact hp.parallel_implies_weaklyParallel _ (hp.concurrent_implies_parallel _ (by rw [← hc]; exact h _ (by simp [Scheduler.queryEnv])))

/-- A scheduler reporting `parallel` provides at least `weakly_parallel`. -/
theorem Scheduler.progressCorrect_parallel (resourceProvides : Resource → ForwardProgressGuarantee → Bool)
    (hp : ProgressProvided resourceProvides) (s : Scheduler)
    (h : s.ProgressCorrect resourceProvides) (hp' : s.progress = .parallel) :
    resourceProvides s.resource .weaklyParallel = true :=
  hp.parallel_implies_weaklyParallel _ (by rw [← hp']; exact h _ (by simp [Scheduler.queryEnv]))

/-! ## [exec.get.await.adapt]: `execution::get_await_completion_adaptor` -/

/-- [exec.get.await.adapt]/2: `get_await_completion_adaptor(env)` is expression-equivalent to
`MANDATE-NOTHROW(AS-CONST(env).query(get_await_completion_adaptor))`. -/
def getAwaitCompletionAdaptor (env : Env) : Res Value :=
  mandateNoThrow ((Env.asConst env).query .getAwaitCompletionAdaptor [])

/-- [exec.get.await.adapt]/3: `forwarding_query(get_await_completion_adaptor)` is `true`. -/
theorem forwardingQuery_getAwaitCompletionAdaptor (d : Ty → Bool) :
    forwardingQuery d (queryObject .getAwaitCompletionAdaptor) = Res.pure true :=
  forwardingQuery_queryObject d _


/-! ## Variants with an explicit table of queryable objects -/

/-- `TRY-QUERY(q, tag, envs...)` where a value that is not a scheduler is looked up in an
explicit table of queryable objects keyed by type. -/
def tryQueryValueWith (lookup : Ty → Option Env) (q : Res Value) (tag : QueryTag) (envs : List Env) : Res Value :=
  Res.bind q (fun v =>
    match v.asQueryable with
    | some o => tryQueryEnvs o tag envs
    | none => match lookup v.typeOf with
      | some o => tryQueryEnvs o tag envs
      | none => Res.illFormed)

/-- `get_completion_scheduler<tag>(q, envs...)` with the object table `lookup`. -/
def getCompletionSchedulerWith (lookup : Ty → Option Env) (tag : CompletionTag) (q : Res Value) (envs : List Env) : Res Value :=
  if (recurseQuery 4 tag (tryQueryValueWith lookup q (.getCompletionScheduler tag) envs) envs).wellFormed then
    recurseQuery 4 tag (tryQueryValueWith lookup q (.getCompletionScheduler tag) envs) envs
  else match q.value? >>= (·.asScheduler) with
    | some _ => if envs.isEmpty then Res.illFormed else q
    | none => Res.illFormed

theorem tryQueryValueWith_lookup (lookup : Ty → Option Env) {ty : Ty} (o : Env) (tag : QueryTag) (envs : List Env)
    (h : lookup ty = some o) : tryQueryValueWith lookup (Res.pure (Value.other ty)) tag envs = tryQueryEnvs o tag envs := by
  simp only [tryQueryValueWith, Res.pure, Res.bind, Value.asQueryable, Value.typeOf, h]

/-- With a table: if the table yields no scheduler for `q` and `q` is not itself a scheduler,
`get_completion_scheduler` is ill-formed. -/
theorem getCompletionSchedulerWith_of_illFormedQuery (lookup : Ty → Option Env) (tag : CompletionTag)
    (q : Res Value) (envs : List Env) (hq : tryQueryValueWith lookup q (.getCompletionScheduler tag) envs = Res.illFormed)
    (hns : q.value? >>= (·.asScheduler) = none) :
    getCompletionSchedulerWith lookup tag q envs = Res.illFormed := by
  simp only [getCompletionSchedulerWith]
  rw [hq, recurseQuery_of_illFormed]
  have hw : ((Res.illFormed : Res Value)).wellFormed = false := rfl
  rw [hw]
  simp only [Bool.false_eq_true, ite_false]
  rw [hns]

/-- With a table: a non-scheduler value with no entry yields ill-formed. -/
theorem tryQueryValueWith_of_none (lookup : Ty → Option Env) (v : Value) (tag : QueryTag) (envs : List Env)
    (hv : v.asQueryable = none) (hl : lookup v.typeOf = none) :
    tryQueryValueWith lookup (Res.pure v) tag envs = Res.illFormed := by
  simp only [tryQueryValueWith, Res.pure, Res.bind, hv, hl]

/-- [exec.get.compl.sched]/5 with a table: when the table answers the query for `q` with a
scheduler and `envs` is empty, the result is that scheduler: the recursion stops at `sch1`. -/
theorem getCompletionSchedulerWith_of_table (lookup : Ty → Option Env) {ty : Ty} (o : Env) (tag : CompletionTag)
    (envs : List Env) (h : lookup ty = some o)
    (hq : tryQueryEnvs o (.getCompletionScheduler tag) envs = Res.pure (Value.scheduler s)) :
    getCompletionSchedulerWith lookup tag (Res.pure (Value.other ty)) envs = Res.pure (Value.scheduler s) := by
  simp only [getCompletionSchedulerWith, tryQueryValueWith_lookup _ _ _ _ h, hq]
  rw [recurseQuery_of_scheduler]
  have hw : ((Res.pure (Value.scheduler s) : Res Value)).wellFormed = true := rfl
  rw [hw]
  simp only [ite_true]

/-- [exec.get.compl.sched]/5: with an empty pack of environments the `auto(q)` fallback
does not apply, so a scheduler that answers no completion scheduler query yields ill-formed. -/
theorem getCompletionScheduler_of_scheduler_nil (s : Scheduler) (tag : CompletionTag) :
    getCompletionScheduler tag (Res.pure (Value.scheduler s)) [] = Res.illFormed := by
  simp only [getCompletionScheduler, tryQueryValue_of_scheduler,
    tryQueryEnvs_queryEnv s (.getCompletionScheduler tag) [] (by simp) (by simp)]
  rw [recurseQuery_of_illFormed]
  have hw : ((Res.illFormed : Res Value)).wellFormed = false := rfl
  rw [hw]
  split <;> rfl


/-! ## `get_completion_scheduler` on a sender ([exec.get.compl.sched]/1–/3) -/

/-- [exec.get.compl.sched]/1: `get_completion_scheduler` denotes a query object template,
one query object per completion tag. -/
def completionSchedulerQueryObject (tag : CompletionTag) : Env := queryObject (.getCompletionScheduler tag)

theorem completionSchedulerQueryObject_forwarding (tag : CompletionTag) :
    (completionSchedulerQueryObject tag).query .forwardingQuery [] = Res.pure (Value.bool true) :=
  queryObject_forwarding _

/-- [exec.get.compl.sched]/3: `get_completion_scheduler<Tag>` obtains from a sender's
attributes the completion scheduler associated with `Tag`; the obtained scheduler is
determined by the sender and the tag. -/
def Sender.attrsLookup (sndr : Sender) : Ty → Option Env :=
  fun ty => if sndr.attrs.ty = ty then some sndr.attrs else none

/-- The attributes of `sndr` are found in `sndr`'s own table. -/
theorem Sender.attrsLookup_self (sndr : Sender) : sndr.attrsLookup sndr.attrs.ty = some sndr.attrs := by
  simp only [Sender.attrsLookup, ite_true]

def Sender.completionSchedulerOf (tag : CompletionTag) (sndr : Sender) (envs : List Env) : Res Value :=
  getCompletionSchedulerWith sndr.attrsLookup tag (Res.pure (Value.other sndr.attrs.ty)) envs

/-- [exec.get.compl.sched]/2: the precondition of /3: `sndr` is a sender whose attributes
answer `get_completion_scheduler<Tag>(get_env(sndr), envs...)` with the scheduler `sch`. -/
structure CompletionSchedulerOfSender (tag : CompletionTag) (sndr : Sender) (envs : List Env)
    (sch : Scheduler) (isSender : Sender → Bool) : Prop where
  /-- `sender<decltype((sndr))>` -/
  sender : isSender sndr = true
  /-- `get_completion_scheduler<Tag>(get_env(sndr), envs...)` is well-formed and denotes `sch` -/
  denotes : sndr.completionSchedulerOf tag envs = Res.pure (Value.scheduler sch)

theorem Sender.completionSchedulerOf_denotes {tag : CompletionTag} {sndr : Sender} {envs : List Env}
    {sch : Scheduler} {isSender : Sender → Bool} (h : CompletionSchedulerOfSender tag sndr envs sch isSender) :
    sndr.completionSchedulerOf tag envs = Res.pure (Value.scheduler sch) := h.denotes

/-! ## `get_await_completion_adaptor` ([exec.get.await.adapt]/1) -/

/-- [exec.get.await.adapt]/1: a queryable object's associated awaitable completion adaptor,
as the type `A` of the `as_awaitable` adaptor returned for an awaiter of that type. -/
def Env.HasAwaitCompletionAdaptor (o : Env) (a : Ty) : Prop :=
  getAwaitCompletionAdaptor o = Res.pure (Value.awaitAdaptor a)

theorem Env.hasAwaitCompletionAdaptor_of_query {o : Env} {a : Ty}
    (h : (Env.asConst o).query .getAwaitCompletionAdaptor [] = Res.pure (Value.awaitAdaptor a))
    (_hn : Res.MandateNoThrow ((Env.asConst o).query .getAwaitCompletionAdaptor [])) :
    o.HasAwaitCompletionAdaptor a := by
  unfold Env.HasAwaitCompletionAdaptor getAwaitCompletionAdaptor mandateNoThrow
  rw [h]

/-- An object whose const and non-const queries agree answers the adaptor query on
`asConst` itself. -/
theorem Env.hasAwaitCompletionAdaptor_of_constCorrect {o : Env} {a : Ty} (hc : ConstCorrect o)
    (h : o.query .getAwaitCompletionAdaptor [] = Res.pure (Value.awaitAdaptor a))
    (_hn : Res.MandateNoThrow (o.query .getAwaitCompletionAdaptor [])) :
    o.HasAwaitCompletionAdaptor a := by
  unfold Env.HasAwaitCompletionAdaptor getAwaitCompletionAdaptor mandateNoThrow asConst
  exact ((hc .getAwaitCompletionAdaptor []).symm.trans h)

end CppStd.Exec.Part01
