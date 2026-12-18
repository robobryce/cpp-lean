import CppStd.Exec.Part03.Signatures

/-!
# Parameters: concepts and exposition-only entities owned by other subclauses

This unit uses many entities that are defined elsewhere in clause 20 and in
the core language: the `sender` concepts, queryables, stop tokens, scope
tokens, and the exposition-only environment combinators. They are not in
`CppStd.Core`, so they are modelled here as parameters (`Traits`, `Queryable`)
and as minimal local definitions, each citing the subclause that owns it.
-/

namespace CppStd.Exec.Part03

/-! ## Queryables ([exec.queryable]) -/

/-- The query objects this unit needs ([exec.queryable], [exec.ctx]): the
allocation and scheduler queries of [exec.queryable], the stop token query of
[thread.stoptoken], the completion-domain and domain queries of
[exec.domains], the `forwarding_query` query object ([exec.fwd.env]), and any
other query object by name. -/
inductive QueryTag where
  /-- `get_allocator`. -/
  | getAllocator
  /-- `get_scheduler`. -/
  | getScheduler
  /-- `get_start_scheduler`. -/
  | getStartScheduler
  /-- `get_delegation_scheduler`. -/
  | getDelegationScheduler
  /-- `get_stop_token`. -/
  | getStopToken
  /-- `get_completion_domain<Tag>` for a tag `t`. -/
  | getCompletionDomain (t : CompletionTag)
  /-- `get_domain`. -/
  | getDomain
  /-- `forwarding_query`. -/
  | forwardingQuery
  /-- Any other query object. -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The result of a query: a value of some type. -/
abbrev QueryResult := (t : Ty) × Val t

/-- A queryable object ([exec.queryable]/1): a query object `q` applied to it
either yields a result (`query? q = some r`) or is ill-formed (`none`). The
`noexcept` operator is applicable exactly to the well-formed queries. -/
structure Queryable where
  /-- `env.query(q, args...)`: the result, or `none` if ill-formed. -/
  query? : QueryTag → Option QueryResult
  /-- `noexcept(env.query(q, args...))`, when that expression is well-formed. -/
  noexcept? : QueryTag → Option Bool
  /-- A query is well-formed exactly when its `noexcept` expression is. -/
  law : ∀ q, (query? q).isSome = (noexcept? q).isSome

/-- The exposition-only concept `has-query<Env, QueryTag, Args...>`
([exec.env]/7): the query expression is well-formed. -/
def Queryable.hasQuery (e : Queryable) (q : QueryTag) : Bool := (e.query? q).isSome

/-- `MAKE-ENV(q, v)` ([exec.general]): a queryable whose `query(q, args...)`
has value `v`. -/
def makeEnv (q : QueryTag) (r : QueryResult) : Queryable where
  query? q' := if q' = q then some r else none
  noexcept? q' := if q' = q then some true else none
  law q' := by
    by_cases h : q' = q <;> simp [h]

theorem makeEnv_query (q : QueryTag) (r : QueryResult) :
    (makeEnv q r).query? q = some r := by simp [makeEnv]

/-- `JOIN-ENV(env1, env2)` ([exec.general]): `env3.query(q, as...)` is
`env1.query(q, as...)` if well-formed, otherwise `env2.query(q, as...)` if
well-formed, otherwise ill-formed. -/
def joinEnv (e1 e2 : Queryable) : Queryable where
  query? q := (e1.query? q).orElse fun _ => e2.query? q
  noexcept? q := (e1.noexcept? q).orElse fun _ => e2.noexcept? q
  law q := by
    have l1 := e1.law q
    have l2 := e2.law q
    cases hq : e1.query? q <;> cases hn : e1.noexcept? q <;> rw [hq, hn] at l1 <;> simp_all


theorem joinEnv_query_of_some {e1 e2 : Queryable} {q : QueryTag} {r : QueryResult}
    (h : e1.query? q = some r) : (joinEnv e1 e2).query? q = some r := by
  simp [joinEnv, h]

theorem joinEnv_query_of_none {e1 e2 : Queryable} {q : QueryTag} {r : QueryResult}
    (h1 : e1.query? q = none) (h2 : e2.query? q = some r) : (joinEnv e1 e2).query? q = some r := by
  simp [joinEnv, h1, h2]

/-- `FWD-ENV(env)` ([exec.general]): a queryable for which `query(q, as...)` is
ill-formed unless `forwarding_query(q)` is `true`, and otherwise is
`env.query(q, as...)`. `forwardingQuery` models `forwarding_query(q)`. -/
def fwdEnv (forwardingQuery : QueryTag → Bool) (e : Queryable) : Queryable where
  query? q := if forwardingQuery q then e.query? q else none
  noexcept? q := if forwardingQuery q then e.noexcept? q else none
  law q := by
    by_cases h : forwardingQuery q <;> simp [h, e.law q]

theorem fwdEnv_query_of_forwarding {e : Queryable} (forwardingQuery : QueryTag → Bool)
    {q : QueryTag} (h : forwardingQuery q = true) : (fwdEnv forwardingQuery e).query? q = e.query? q := by
  simp [fwdEnv, h]

theorem fwdEnv_query_of_not_forwarding {e : Queryable} (forwardingQuery : QueryTag → Bool)
    {q : QueryTag} (h : forwardingQuery q = false) : (fwdEnv forwardingQuery e).query? q = none := by
  simp [fwdEnv, h]

/-! ## Type traits and concepts owned elsewhere -/

/-- Facts about the types of a program that this unit takes as parameters.
Each field models a concept or type trait owned by another subclause; the
`laws` record the implications the draft states between them. -/
structure Traits where
  /-- `sender<S>` ([exec.snd.concepts]/2). -/
  sender : Ty → Bool
  /-- `sender_in<S, Env>` ([exec.snd.concepts]/2). -/
  senderIn : Ty → Ty → Bool
  /-- `queryable<Env>` ([exec.queryable]/2). -/
  queryable : Ty → Bool
  /-- `scope_token<Token>` ([exec.scope.concepts]). -/
  scopeToken : Ty → Bool
  /-- `stoppable_token<Token>` ([thread.stoptoken.concepts]). -/
  stoppableToken : Ty → Bool
  /-- `unstoppable_token<Token>` ([thread.stoptoken.concepts]). -/
  unstoppableToken : Ty → Bool
  /-- `movable-value<T>` ([exec.general]/1). -/
  movableValue : Ty → Bool
  /-- `is_constructible_v<A, B>`. -/
  constructible : Ty → Ty → Bool
  /-- `is_nothrow_constructible_v<decay_t<T>, T>`. -/
  nothrowDecayCopyable : Ty → Bool
  /-- `copy_constructible<T>`. -/
  copyConstructible : Ty → Bool
  /-- `is_nothrow_copy_constructible_v<T>`. -/
  nothrowCopyConstructible : Ty → Bool
  /-- `nothrow-callable<connect_t, S, R>`. -/
  nothrowConnect : Ty → Ty → Bool
  /-- `forwarding_query(q)`. -/
  forwardingQuery : QueryTag → Bool
  /-- `completion_signatures_of_t<S, E>`; meaningful when `senderIn S E`. -/
  sigsOf : Ty → Ty → CompletionSignatures
  /-- `env_of_t<R>`. -/
  envOf : Ty → Ty
  /-- `sender_to<S, R>` ([exec.snd.concepts]/2). -/
  senderTo : Ty → Ty → Bool
  /-- `receiver_of<R, CS>` ([exec.rcvr.concepts]). -/
  receiverOf : Ty → CompletionSignatures → Bool
  /-- `sender<S>` implies `sender_in<S, E>` for any queryable `E`
  whose completion signatures are computable: here `queryable E`. -/
  law_senderIn_sender : ∀ s e, senderIn s e = true → sender s = true
  /-- `sender_in<S, Env>` requires `queryable<Env>`. -/
  law_senderIn_queryable : ∀ s e, senderIn s e = true → queryable e = true
  /-- `unstoppable_token<T>` refines `stoppable_token<T>` ([thread.stoptoken.concepts]). -/
  law_unstoppable_stoppable : ∀ t, unstoppableToken t = true → stoppableToken t = true
  /-- `sender_to<S, R>` implies `sender_in<S, env_of_t<R>>` and
  `receiver_of<R, completion_signatures_of_t<S, env_of_t<R>>>`. -/
  law_senderTo : ∀ s r, senderTo s r = true →
    senderIn s (envOf r) = true ∧ receiverOf r (sigsOf s (envOf r)) = true

/-- A stop token as seen by the `stoppable_token` concept
([thread.stoptoken.concepts]): it reports whether a stop was requested and
whether one is possible. -/
structure StopToken where
  /-- `tok.stop_requested()`. -/
  stopRequested : Bool
  /-- `tok.stop_possible()`. -/
  stopPossible : Bool
  deriving Repr, DecidableEq

/-- `unstoppable_token<T>`: `stop_possible()` is always `false`. -/
def StopToken.unstoppable (t : StopToken) : Bool := !t.stopPossible

/-- [thread.stoptoken.concepts]: `stop_requested()` implies `stop_possible()`
was `true` (a stop can only be requested if it was possible). -/
def StopToken.valid (t : StopToken) : Prop := t.stopRequested → t.stopPossible

/-! ## `AS-EXCEPT-PTR` ([exec.general]/3) -/

/-- `AS-EXCEPT-PTR(err)`: `err` if it is an `exception_ptr`;
`make_exception_ptr(system_error(err))` if it is an `error_code`;
`make_exception_ptr(err)` otherwise. -/
def asExceptPtr {t : Ty} (v : Val t) : Exception :=
  match t, v with
  | .exceptionPtr, Val.exceptionPtrVal e => e
  | .errorCode, Val.errorCodeVal c => .mk (.systemError c) (.systemErrorVal c)
  | _, v => .mk _ v

/-- An `exception_ptr` passed to `set_error` is forwarded unchanged. -/
theorem asExceptPtr_exceptionPtr (e : Exception) :
    asExceptPtr (Val.exceptionPtrVal e) = e := rfl

/-- An `error_code` passed to `set_error` becomes a `system_error` exception. -/
theorem asExceptPtr_errorCode (c : ErrorCode) :
    asExceptPtr (Val.errorCodeVal c) = .mk (.systemError c) (.systemErrorVal c) := rfl

/-- Any other error object is captured by `make_exception_ptr`. -/
theorem asExceptPtr_other (t : Ty) (v : Val t) (h : t ≠ .exceptionPtr)
    (h' : t ≠ .errorCode) : asExceptPtr v = .mk t v := by
  cases t with
  | exceptionPtr => exact absurd rfl h
  | errorCode => exact absurd rfl h'
  | _ => rfl

end CppStd.Exec.Part03
