import CppStd.Exec.Part03.Traits

/-!
# [exec.envs] Queryable utilities: [exec.prop] `execution::prop` and
# [exec.env] `execution::env`

`prop` builds a queryable object from a query object and a value; `env`
builds one from several queryable objects, resolving queries in lexical
order. Both are modelled on the `Queryable` interface of `Traits.lean`.
-/

namespace CppStd.Exec.Part03

/-! ## [exec.prop] Class template `prop` -/

/-- `unwrap_reference_t<T>` ([const.eval]): a reference type is unwrapped to
its referent type. -/
def unwrapReference (t : Ty) : Ty := t.decay

/-- [exec.prop]/1: `prop<QueryTag, ValueType>` holds the query object
`query_` and the value `value_`; `query(QueryTag, auto&&...)` returns a
constant reference to `value_`. -/
structure ExecProp where
  /-- `query_`. -/
  query_ : QueryTag
  /-- `value_`: a value of type `ValueType = unwrap_reference_t<ValueType>`. -/
  value_ : QueryResult
  /-- [exec.prop]/2: the mandate `callable<QueryTag, prop-like<ValueType>>`
  is modelled by this flag; the type is well-formed only when it holds. -/
  callable : Bool

instance : Inhabited ExecProp where
  default := ⟨.getAllocator, ⟨.int, .intVal 0⟩, true⟩

/-- The stored `value_` of `prop(q, r)`: `r` with its reference unwrapped. -/
def Prop.stored (r : QueryResult) : QueryResult :=
  ⟨unwrapReference r.1, Val.decayVal r.1 r.2⟩

/-- The deduction guide `prop(QueryTag, ValueType) -> prop<QueryTag,
unwrap_reference_t<ValueType>>`. -/
def prop (q : QueryTag) (r : QueryResult) (callable : Bool) : ExecProp :=
  ⟨q, Prop.stored r, callable⟩

/-- `p.query(q, args...)`: well-formed exactly for the query object `p.query_`,
in which case it returns `value_`; any extra arguments are ignored. -/
def ExecProp.query? (p : ExecProp) (q : QueryTag) : Option QueryResult :=
  if q = p.query_ then some p.value_ else none

/-- `noexcept(p.query(q, ...))`: the query is `noexcept`. -/
def ExecProp.noexcept? (p : ExecProp) (q : QueryTag) : Option Bool :=
  if q = p.query_ then some true else none

/-- The query of a `prop` is well-formed iff the query object matches. -/
theorem ExecProp.query?_isSome_iff (p : ExecProp) (q : QueryTag) :
    (p.query? q).isSome = (q == p.query_) := by
  simp [ExecProp.query?]
  split <;> simp_all

/-- A `prop` is a queryable object. -/
def ExecProp.toQueryable (p : ExecProp) : Queryable where
  query? := p.query?
  noexcept? := p.noexcept?
  law := by
    intro q
    simp [ExecProp.query?, ExecProp.noexcept?]
    split <;> rfl

/-- Querying a `prop` with its own query object yields `value_`. -/
theorem ExecProp.toQueryable_query_self (p : ExecProp) :
    p.toQueryable.query? p.query_ = some p.value_ := by
  simp [ExecProp.toQueryable, ExecProp.query?]

/-- Querying a `prop` with another query object is ill-formed. -/
theorem ExecProp.toQueryable_query_other (p : ExecProp) {q : QueryTag} (h : q ≠ p.query_) :
    p.toQueryable.query? q = none := by
  simp [ExecProp.toQueryable, ExecProp.query?, h]

/-- Whether `a = b` is well-formed for a type of the model. The library
types `prop<QueryTag, ValueType>` and `env<Envs...>` are not assignable
([exec.prop]/4, [exec.env]/3); scalar, tuple and list types are. -/
def Ty.isAssignable : Ty → Bool
  | .atom "prop" => false
  | .atom "env" => false
  | .tuple _ => true
  | .int => true
  | .float => true
  | .bool => true
  | _ => false

/-- [exec.prop]/4: specializations of `prop` are not assignable. -/
theorem prop_not_assignable : (Ty.atom "prop").isAssignable = false := by decide

/-- [exec.prop]/3 (example): `prop(get_allocator, my_alloc{})` makes an
environment whose `get_allocator` query returns the allocator. -/
def parameterizeEnv (allocator : QueryResult) : ExecProp :=
  prop .getAllocator allocator true

/-- [exec.prop]/3: querying the example environment for `get_allocator`
returns the allocator. -/
theorem parameterizeEnv_query (allocator : QueryResult) :
    (parameterizeEnv allocator).toQueryable.query? .getAllocator = some (Prop.stored allocator) := by
  simp [parameterizeEnv, prop, ExecProp.toQueryable, ExecProp.query?]

/-! ## [exec.env] Class template `env` -/

/-- [exec.env]/1: `env<Envs...>` holds the queryable subobjects `envs`. -/
structure Env where
  /-- `envs_0`, `envs_1`, ..., in lexical order. -/
  envs : List Queryable
  deriving Inhabited

/-- The deduction guide `env(Envs...) -> env<unwrap_reference_t<Envs>...>`:
references are unwrapped on construction. -/
def env (envs : List Queryable) : Env := ⟨envs⟩

/-- The exposition-only concept `has-query<Env, QueryTag, Args...>`
([exec.env]/8). -/
def Env.hasQuery (e : Env) (q : QueryTag) : Bool := e.envs.any (·.hasQuery q)

/-- [exec.env]/9: `fe`, the first element of `envs` whose `query(q, args...)`
is well-formed. -/
def Env.firstWithQuery (e : Env) (q : QueryTag) : Option Queryable :=
  e.envs.find? (·.hasQuery q)

/-- The first element with a query has the query. -/
theorem Env.firstWithQuery_hasQuery {e : Env} {q : QueryTag} {fe : Queryable}
    (h : e.firstWithQuery q = some fe) : fe.hasQuery q = true :=
  by
    simp only [Env.firstWithQuery] at h
    exact List.find?_some (p := fun x => x.hasQuery q) (a := fe) h

/-- The first element with a query is a subobject of the `env`. -/
theorem Env.firstWithQuery_mem {e : Env} {q : QueryTag} {fe : Queryable}
    (h : e.firstWithQuery q = some fe) : fe ∈ e.envs :=
  List.mem_of_find?_eq_some h

/-- [exec.env]/6: the `constraints` of `env::query`: some subobject has the
query, i.e. `fe` exists. -/
theorem Env.hasQuery_iff_firstWithQuery (e : Env) (q : QueryTag) :
    e.hasQuery q = true ↔ (e.firstWithQuery q).isSome = true := by
  simp only [Env.hasQuery, Env.firstWithQuery, Queryable.hasQuery]
  induction e.envs with
  | nil => simp
  | cons fe rest ih =>
    cases h : fe.hasQuery q with
    | true => simp
    | false => simp [ih]

/-- [exec.env]/7: `env::query(q, args...)` is well-formed iff some subobject
has the query, and then returns `fe.query(q, args...)`. -/
def Env.query? (e : Env) (q : QueryTag) : Option QueryResult :=
  (e.firstWithQuery q).bind (·.query? q)

/-- [exec.env]/10: `noexcept(fe.query(q, args...))`. -/
def Env.noexcept? (e : Env) (q : QueryTag) : Option Bool :=
  (e.firstWithQuery q).bind (·.noexcept? q)

/-- An `env` is a queryable object. -/
def Env.toQueryable (e : Env) : Queryable where
  query? := e.query?
  noexcept? := e.noexcept?
  law := by
    intro q
    simp only [Env.query?, Env.noexcept?]
    cases h : e.firstWithQuery q with
    | none => rfl
    | some fe =>
      simp only [Option.bind_some]
      rw [Queryable.law fe q]

/-- Querying an `env` resolves to the first subobject that has the query
([exec.env]/7). -/
theorem Env.toQueryable_query_first {e : Env} {q : QueryTag} {fe : Queryable}
    (h : e.firstWithQuery q = some fe) {r : QueryResult} (hf : fe.query? q = some r) :
    e.toQueryable.query? q = some r := by
  show Env.query? e q = some r
  rw [Env.query?, h, Option.bind_some, hf]

/-- Querying an `env` with no subobject having the query is ill-formed. -/
theorem Env.toQueryable_query_none {e : Env} {q : QueryTag}
    (h : e.hasQuery q = false) : e.toQueryable.query? q = none := by
  have hf : e.firstWithQuery q = none := by
    rw [Env.firstWithQuery, List.find?_eq_none]
    rw [Env.hasQuery, List.any_eq_false] at h
    exact h
  show Env.query? e q = none
  rw [Env.query?, hf]
  rfl

/-- [exec.env]/5 (example): an environment with `get_allocator` and
`get_scheduler` properties. -/
def exampleEnv (allocator scheduler : QueryResult) : Env :=
  env [(prop .getAllocator allocator true).toQueryable, (prop .getScheduler scheduler true).toQueryable]

/-- [exec.env]/5: the example environment answers `get_allocator` with the
allocator property and `get_scheduler` with the scheduler property. -/
theorem exampleEnv_query (allocator scheduler : QueryResult) :
    (exampleEnv allocator scheduler).toQueryable.query? .getAllocator = some (Prop.stored allocator) ∧
      (exampleEnv allocator scheduler).toQueryable.query? .getScheduler = some (Prop.stored scheduler) := by
  constructor
  · have hf : (exampleEnv allocator scheduler).firstWithQuery .getAllocator
        = some (prop .getAllocator allocator true).toQueryable := by
      simp [exampleEnv, env, prop, Env.firstWithQuery, Queryable.hasQuery, ExecProp.toQueryable, ExecProp.query?,
        ]
    exact Env.toQueryable_query_first hf (ExecProp.toQueryable_query_self _)
  · have hf : (exampleEnv allocator scheduler).firstWithQuery .getScheduler
        = some (prop .getScheduler scheduler true).toQueryable := by
      simp [exampleEnv, env, prop, Env.firstWithQuery, Queryable.hasQuery, ExecProp.toQueryable, ExecProp.query?]
    exact Env.toQueryable_query_first hf (ExecProp.toQueryable_query_self _)

/-- [exec.env]/3: specializations of `env` are not assignable. -/
theorem env_not_assignable : (Ty.atom "env").isAssignable = false := by decide

end CppStd.Exec.Part03
