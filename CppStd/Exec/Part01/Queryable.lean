import CppStd.Exec.Part01.Model

/-!
# [exec.queryable] Queries and queryables
-/

namespace CppStd.Exec.Part01

/-! ## Query objects -/

/-- The types (tags) of query objects used in [exec]. -/
inductive QueryTag where
  /-- `forwarding_query_t` ([exec.fwd.env]) -/
  | forwardingQuery
  /-- `get_allocator_t` ([exec.get.allocator]) -/
  | getAllocator
  /-- `get_scheduler_allocator_t` ([exec.get.scheduler.allocator]) -/
  | getSchedulerAllocator
  /-- `get_stop_token_t` ([exec.get.stop.token]) -/
  | getStopToken
  /-- `get_domain_t` ([exec.get.domain]) -/
  | getDomain
  /-- `get_scheduler_t` ([exec.get.scheduler]) -/
  | getScheduler
  /-- `get_start_scheduler_t` ([exec.get.start.scheduler]) -/
  | getStartScheduler
  /-- `get_delegation_scheduler_t` ([exec.get.delegation.scheduler]) -/
  | getDelegationScheduler
  /-- `get_forward_progress_guarantee_t` ([exec.get.fwd.progress]) -/
  | getForwardProgressGuarantee
  /-- `get_completion_scheduler_t<Tag>` ([exec.get.compl.sched]) -/
  | getCompletionScheduler (tag : CompletionTag)
  /-- `get_completion_domain_t<Tag>` ([exec.get.compl.domain]); `none` is `void` -/
  | getCompletionDomain (tag : Option CompletionTag)
  /-- `get_await_completion_adaptor_t` ([exec.get.await.adapt]) -/
  | getAwaitCompletionAdaptor
  /-- a program-defined query object, named by the number of its entity -/
  | user (id : Nat)
  deriving Repr, DecidableEq, Inhabited

instance : BEq QueryTag := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq QueryTag := ⟨fun h => by
  simp only [BEq.beq, decide_eq_true_eq] at h; exact h⟩

/-! ## Queryable objects -/

/-- A queryable object ([exec.queryable.general]/1): a read-only collection of
key/value pairs. `query` is the member `o.query(tag, args...)` on the object
itself, `queryConst` the same member on `AS-CONST(o)`. `memberGetEnv` is the
member `o.get_env()` used by `execution::get_env` ([exec.get.env]). -/
structure Env where
  /-- the type `O` of the object -/
  ty : Ty := .entity 0
  /-- `o.query(tag, args...)`: `none` when ill-formed -/
  query : QueryTag → List Value → Res Value := fun _ _ => Res.illFormed
  /-- `AS-CONST(o).query(tag, args...)` -/
  queryConst : QueryTag → List Value → Res Value := fun _ _ => Res.illFormed
  /-- `o.get_env()`: `none` when ill-formed -/
  memberGetEnv : Option Env := none
  /-- if `o` is a scheduler, the resource and index it refers to -/
  scheduler? : Option Scheduler := none
  deriving Inhabited

namespace Env

/-- `env<>{}` ([execution.syn], [exec.env]): answers no query. -/
def empty : Env := {}

/-- A queryable object whose const and non-const views agree and that answers
queries with the given function. -/
def simple (f : QueryTag → List Value → Res Value) : Env :=
  { query := f, queryConst := f }

/-- A scheduler object referring to the given scheduler; answers no query by itself. -/
def ofScheduler (s : Scheduler) : Env := { scheduler? := some s }

/-- [exec.queryable.general]/2: `q(env, args...)` equals `q(cenv, args...)` for
every query object and arguments. -/
def ConstCorrect (o : Env) : Prop := ∀ q args, o.query q args = o.queryConst q args

/-- [exec.general]/9: `AS-CONST(expr)`, expression-equivalent to
`[](const auto& x) noexcept -> const auto& { return x; }(expr)`: the object
viewed through a `const` reference. -/
def asConst (o : Env) : Env :=
  { ty := o.ty
    query := o.queryConst
    queryConst := o.queryConst
    memberGetEnv := o.memberGetEnv
    scheduler? := o.scheduler? }

@[simp] theorem asConst_idem (o : Env) : asConst (asConst o) = asConst o := rfl

@[simp] theorem asConst_query (o : Env) (q : QueryTag) (args : List Value) :
    (asConst o).query q args = o.queryConst q args := rfl

theorem asConst_constCorrect (o : Env) : (asConst o).ConstCorrect := fun _ _ => rfl

theorem simple_constCorrect (f : QueryTag → List Value → Res Value) : (simple f).ConstCorrect := fun _ _ => rfl

/-- [exec.general]/9: the lambda is `noexcept`, so `AS-CONST(expr)` does not throw. -/
theorem asConst_noThrow (o : Env) : Res.MandateNoThrow (Res.pure (asConst o)) := rfl

/-- A queryable object is const-correct once its two views agree; in
particular a `simple` object or any `AS-CONST` view is. -/
theorem constCorrect_of_asConst (o : Env) (h : o.ConstCorrect) : o = asConst o := by
  cases o with
  | mk ty q qc m s =>
      simp only [asConst, ConstCorrect] at h ⊢
      rw [Env.mk.injEq]
      have hq : q = qc := funext fun a => funext fun b => h a b
      simp only [hq]; trivial

/-- [exec.queryable.general]/3: the type of a query expression cannot be `void`. -/
def NonVoidResults (o : Env) : Prop := ∀ q args v, o.query q args = Res.pure v → v.typeOf ≠ Ty.void

/-- [exec.queryable.general]/4: queries are equality-preserving and do not
modify the query object or its arguments. In this model a query is a function
of the object and its arguments, so this holds of every queryable object. -/
theorem query_congr (o : Env) (q : QueryTag) {args args' : List Value} (h : args = args') :
    o.query q args = o.query q args' := by rw [h]

/-- [exec.queryable.general]/6: unless otherwise specified, the result of a
query is valid as long as the queryable object is. `objValid` tells at which
time the object is valid, `resultValid` at which times a result is valid. -/
def ResultOutlivesNothing (o : Env) (objValid : Nat → Bool) (resultValid : Value → Nat → Bool) : Prop :=
  ∀ q args t v, objValid t = true → o.query q args = Res.pure v → resultValid v t = true

end Env

/-- The scheduler as a queryable object ([exec.sched]/1 `queryable<Sch>`):
it answers `get_domain` and `get_forward_progress_guarantee` and nothing else. -/
def Scheduler.queryEnv (s : Scheduler) : Env :=
  { Env.ofScheduler s with
    query := fun tag _ => match tag with
      | .getDomain => Res.pure (Value.domain s.domain)
      | .getForwardProgressGuarantee => Res.pure (Value.progress s.progress)
      | _ => Res.illFormed
    queryConst := fun tag _ => match tag with
      | .getDomain => Res.pure (Value.domain s.domain)
      | .getForwardProgressGuarantee => Res.pure (Value.progress s.progress)
      | _ => Res.illFormed }

@[simp] theorem Scheduler.queryEnv_scheduler (s : Scheduler) : (Scheduler.queryEnv s).scheduler? = some s := rfl

@[simp] theorem Scheduler.queryEnv_domain (s : Scheduler) :
    (Scheduler.queryEnv s).query .getDomain args = Res.pure (Value.domain s.domain) := by
  cases args <;> rfl



/-- A query object: a customization point object whose type has tag `tag`.
`derivesForwardingQueryT` says whether `derived_from<Q, forwarding_query_t>` holds,
`queryable` is the query object itself as a queryable object (so that
`q.query(forwarding_query)` can be formed), and `semantics` are the semantic
requirements the query imposes on its results. -/
structure QueryObject where
  /-- the type of the query object -/
  tag : QueryTag
  /-- `derived_from<Q, forwarding_query_t>` -/
  derivesForwardingQueryT : Bool := false
  /-- the query object as a queryable object -/
  queryable : Env := Env.empty
  /-- semantic requirements imposed on invocations of this query ([exec.queryable.general]/1) -/
  semantics : Env → List Value → Value → Prop := fun _ _ _ => True
  deriving Inhabited

/-- [exec.queryable.general]/1: a query is an invocation of a query object with
a queryable object as first argument and additional arguments. -/
structure Query where
  /-- the query object -/
  obj : QueryObject
  /-- the queryable object -/
  env : Env
  /-- additional arguments -/
  args : List Value
  deriving Inhabited

/-- [exec.queryable.general]/5: for a query object `q` and arguments, the
invocation `q(env, args...)` is expression-equivalent to the member
`env.query(q, args...)` when that is well-formed; this is the hook through
which program-defined query objects read a queryable object. -/
def Env.memberQuery (o : Env) (q : QueryObject) (args : List Value) : Res Value :=
  o.query q.tag args

/-- [exec.queryable.general]/5: the result of a query via the member syntax. -/
def Query.result (q : Query) : Res Value := q.env.query q.obj.tag q.args

/-- A query whose result satisfies the semantic requirements of its query object. -/
def Query.MeetsSemantics (q : Query) : Prop :=
  ∀ v, q.result = Res.pure v → q.obj.semantics q.env q.args v

/-! ## The `queryable` concept -/

/-- The exposition-only concept `queryable` ([exec.queryable.concept]/1):
`destructible<T>`. `destructible` is a parameter owned by [concept.destructible]. -/
def QueryableConcept (destructible : Ty → Bool) (o : Env) : Prop := destructible o.ty = true

/-- [exec.queryable.concept]/2: `Env` models `queryable` if every well-formed
invocation `q(env, args...)` meets the semantic requirements imposed by `q`. -/
def ModelsQueryable (destructible : Ty → Bool) (o : Env) : Prop :=
  QueryableConcept destructible o ∧
    ∀ q : QueryObject, ∀ args, (o.query q.tag args).wellFormed = true →
      Query.MeetsSemantics ⟨q, o, args⟩

/-- [exec.queryable.concept]/2: a queryable object that answers no query models
the concept as soon as it is destructible. -/
theorem modelsQueryable_empty {destructible : Ty → Bool} (h : destructible Env.empty.ty = true) :
    ModelsQueryable destructible Env.empty := by
  refine ⟨h, ?_⟩
  intro q args hw
  have h0 : Env.empty.query q.tag args = Res.illFormed := rfl
  rw [h0] at hw
  simp only [Res.wellFormed, Res.illFormed] at hw
  exact absurd hw (by simp)

/-- [exec.queryable.concept]/2: a queryable object whose every well-formed query
meets its semantics models the concept. -/
theorem modelsQueryable_of_meetsSemantics {destructible : Ty → Bool} (o : Env)
    (h : destructible o.ty = true)
    (hsem : ∀ (q : QueryObject) args, (o.query q.tag args).wellFormed = true →
      Query.MeetsSemantics ⟨q, o, args⟩) : ModelsQueryable destructible o :=
  ⟨h, hsem⟩

end CppStd.Exec.Part01
