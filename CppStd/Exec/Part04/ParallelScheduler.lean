import CppStd.Exec.Part04.Proxies

/-!
# `parallel_scheduler`, the `parallel_scheduler_replacement` namespace and
`parallel_scheduler_backend` ([exec.par.scheduler], [exec.parschedrepl.general]/1,
[exec.parschedrepl])
-/

namespace CppStd.Exec.Part04

/-! ## `parallel_scheduler` ([exec.par.scheduler]) -/

/-- `parallel_scheduler` ([exec.par.scheduler]/1): an object with unspecified
members that is *associated with* a `shared_ptr` to a backend; the
association is represented by the `backend` member, and
`BACKEND-OF(sch)` is `sch.backend.ptr` ([exec.par.scheduler]/2). -/
structure ParallelScheduler (V : Type) where
  /-- The `shared_ptr<parallel_scheduler_backend>` this scheduler is
  associated with. -/
  backend : SharedPtr (ParallelSchedulerBackend V)

/-- `BACKEND-OF(sch)` is `*ptr` where `sch` is associated with `ptr`. -/
def ParallelScheduler.backendOf (sch : ParallelScheduler V) :
    ParallelSchedulerBackend V := sch.backend.ptr

/-- `parallel_scheduler` models `scheduler` ([exec.par.scheduler]/1): it has
a `schedule` returning a sender completing on it, and an environment. -/
def ParallelScheduler.toScheduler (sch : ParallelScheduler V) (R : Type) : Scheduler R :=
  ⟨sch.backend.owner, Env.empty⟩

/-- `get_forward_progress_guarantee(sch)` has the value
`forward_progress_guarantee::parallel` ([exec.par.scheduler]/3). -/
def ParallelScheduler.forwardProgressGuarantee (_sch : ParallelScheduler V) :
    ForwardProgressGuarantee := .parallel

@[simp] theorem ParallelScheduler.forwardProgressGuarantee_eq (sch : ParallelScheduler V) :
    sch.forwardProgressGuarantee = .parallel := rfl

/-- Two schedulers compare equal iff their backends refer to the same object
([exec.par.scheduler]/4). -/
def ParallelScheduler.equiv (sch sch2 : ParallelScheduler V) : Bool :=
  sch.backend.ownerEqual sch2.backend

theorem ParallelScheduler.equiv_iff (sch sch2 : ParallelScheduler V) :
    sch.equiv sch2 = true ↔ sch.backend.owner = sch2.backend.owner := by
  simp only [ParallelScheduler.equiv, SharedPtr.ownerEqual, beq_iff_eq]

/-- Two schedulers whose backends refer to the same object are equal as
schedulers. -/
theorem ParallelScheduler.toScheduler_eq_of_equiv {sch sch2 : ParallelScheduler V}
    (h : sch.equiv sch2 = true) (R : Type) : sch.toScheduler R = sch2.toScheduler R := by
  have h := (sch.equiv_iff sch2).mp h
  cases sch
  cases sch2
  simp only [ParallelScheduler.toScheduler] at h ⊢
  rw [h]

/-! ### `schedule(sch)` ([exec.par.scheduler]/5-7) -/

/-- What happens when a sender returned by `schedule(sch)` is started with a
receiver: either the backend's `schedule(r, s)` is called, or the completion
is forwarded to the receiver unchanged. -/
inductive ScheduleOutcome (V : Type) where
  /-- `b.schedule(r, s)` was called. -/
  | backend (r : ReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr)
  /-- The completion operation was forwarded unchanged. -/
  | forwarded (c : Completion V ExceptionPtr)

/-- [exec.par.scheduler]/7: if the operation state completes successfully
(`set_value()`), the backend's `schedule(r, s)` is called with `r` a proxy
for `rcvr` and `s` a preallocated backend storage for `r`; all other
completion operations are forwarded unchanged. -/
def ParallelScheduler.scheduleOutcome (_sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr)
    (c : Completion V ExceptionPtr) : ScheduleOutcome V :=
  match c with
  | .value _ => .backend (proxyFor rcvr) s
  | c => .forwarded c

theorem ParallelScheduler.scheduleOutcome_value (sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) (vs : Option V) :
    sch.scheduleOutcome rcvr s (.value vs) = .backend (proxyFor rcvr) s := rfl

/-- On a successful completion the proxy passed to the backend is a proxy
for the receiver. -/
theorem ParallelScheduler.scheduleOutcome_isProxyFor (sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) (vs : Option V)
    (h : sch.scheduleOutcome rcvr s (.value vs) = .backend r s') :
    IsProxyFor r rcvr ∧ s' = s := by
  simp only [ParallelScheduler.scheduleOutcome_value, ScheduleOutcome.backend.injEq] at h
  cases h.1
  exact ⟨proxyFor_isProxyFor rcvr, h.2.symm⟩

/-- The storage is valid for every step before the proxy's first completion
([exec.par.scheduler]/6, [exec.parschedrepl.psb]/3). -/
theorem PreallocatedStorage.validAt_iff (s : PreallocatedStorage V E)
    (trace : List (ProxyEffect V E)) (n : Nat) :
    s.validAt trace n ↔ (match firstCompletion trace with
      | none => True
      | some k => n < k) := by
  cases ht : firstCompletion trace <;> simp [PreallocatedStorage.validAt, ht]

/-- Other completion operations are forwarded unchanged. -/
theorem ParallelScheduler.scheduleOutcome_error (sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) (e : ExceptionPtr) :
    sch.scheduleOutcome rcvr s (.error e) = .forwarded (.error e) := rfl

theorem ParallelScheduler.scheduleOutcome_stopped (sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) :
    sch.scheduleOutcome rcvr s .stopped = .forwarded .stopped := rfl

/-- The effects of the backend's `schedule` on the proxy, when it is called. -/
def ParallelScheduler.backendSchedule (sch : ParallelScheduler V)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) :
    List (ProxyEffect V ExceptionPtr) :=
  sch.backendOf.schedule (proxyFor rcvr) s

/-! ### `get_domain(sch)` ([exec.par.scheduler]/8-12) -/

/-- `child`, `pol`, `shape` and `f` ([exec.par.scheduler]/9): the structured
bindings obtained from `sndr`. -/
def BulkSender.destructure (sndr : BulkSender Sndr) : Sndr × ExecutionPolicy × Nat :=
  ⟨sndr.child, sndr.policy, sndr.shape⟩

theorem BulkSender.destructure_eq (sndr : BulkSender Sndr) :
  sndr.destructure = ⟨sndr.child, sndr.policy, sndr.shape⟩ := rfl

/-- The parallelism flag `p` ([exec.par.scheduler]/10): `true` for
`parallel_policy` and `parallel_unsequenced_policy`, `false` for any other
standard policy, and an implementation-defined value for an
implementation-defined policy. -/
def parallelismFlag (implFlag : Nat → Bool) (pol : ExecutionPolicy) : Bool :=
  match pol with
  | .parallel | .parallelUnsequenced => true
  | .ext id => implFlag id
  | .sequenced => false

@[simp] theorem parallelismFlag_parallel (implFlag : Nat → Bool) :
    parallelismFlag implFlag .parallel = true := rfl

@[simp] theorem parallelismFlag_parallelUnsequenced (implFlag : Nat → Bool) :
    parallelismFlag implFlag .parallelUnsequenced = true := rfl

@[simp] theorem parallelismFlag_sequenced (implFlag : Nat → Bool) :
    parallelismFlag implFlag .sequenced = false := rfl

/-- `p ? shape : 1`: the number of items the backend is told about. -/
def BulkSender.itemCount (implFlag : Nat → Bool) (sndr : BulkSender Sndr) : Nat :=
  if parallelismFlag implFlag sndr.policy then sndr.shape else 1

theorem BulkSender.itemCount_of_parallelism {implFlag : Nat → Bool} {sndr : BulkSender Sndr}
    (h : parallelismFlag implFlag sndr.policy = true) :
    sndr.itemCount implFlag = sndr.shape := by
  simp only [BulkSender.itemCount, h]
  simp

theorem BulkSender.itemCount_of_not_parallelism {implFlag : Nat → Bool} {sndr : BulkSender Sndr}
    (h : parallelismFlag implFlag sndr.policy = false) :
    sndr.itemCount implFlag = 1 := by
  simp only [BulkSender.itemCount, h]
  simp

/-- The result of the domain's `transform_sender`: a sender that, when
started, calls the backend's `schedule_bulk_chunked` or
`schedule_bulk_unchunked` with `p ? shape : 1` and a bulk proxy whose
`execute` runs the callable. -/
structure TransformedBulkSender (Sndr : Type) where
  /-- Which `transform_sender` overload produced it. -/
  kind : BulkKind
  /-- The `child` sender. -/
  child : Sndr
  /-- `p ? shape : 1`. -/
  itemCount : Nat
  /-- The callable applied to an index pair. -/
  fn : Nat → Nat → List (ProxyEffect Unit ExceptionPtr)

/-- `parallel-scheduler-domain` ([exec.par.scheduler]/8): two `transform_sender`
overloads, selected by the sender's tag. -/
def parallelSchedulerDomainTransform (implFlag : Nat → Bool) (k : BulkKind)
    (sndr : BulkSender Sndr) : TransformedBulkSender Sndr :=
  ⟨k, sndr.child, sndr.itemCount implFlag, sndr.fn⟩

/-- [exec.par.scheduler]/11: `r.execute(i, j)` has effects equivalent to
`f(i, j, args...)` if `p` is `true` and `f(0, shape, args...)` otherwise. -/
def chunkedExecute (f : Nat → Nat → List (ProxyEffect V ExceptionPtr)) (p : Bool)
    (shape : Nat) (i j : Nat) : List (ProxyEffect V ExceptionPtr) :=
  if p then f i j else f 0 shape

theorem chunkedExecute_of_parallel {f : Nat → Nat → List (ProxyEffect V ExceptionPtr)}
    {shape : Nat} (i j : Nat) (h : p = true) : chunkedExecute f p shape i j = f i j := by
  simp only [chunkedExecute, h]
  simp

theorem chunkedExecute_of_not_parallel {f : Nat → Nat → List (ProxyEffect V ExceptionPtr)}
    {p : Bool} {shape : Nat} (i j : Nat) (h : p = false) :
    chunkedExecute f p shape i j = f 0 shape := by
  simp only [chunkedExecute, h]
  simp

/-- [exec.par.scheduler]/12: `r.execute(i, i + 1)` has effects equivalent to
`f(i, args...)` if `p` is `true` and to the loop `for (i = 0; i < shape; i++)
f(i, args...)` otherwise. -/
def unchunkedExecute (f : Nat → List (ProxyEffect V ExceptionPtr)) (p : Bool)
    (shape : Nat) (i : Nat) : List (ProxyEffect V ExceptionPtr) :=
  if p then f i else (List.range shape).flatMap f

theorem unchunkedExecute_of_parallel {f : Nat → List (ProxyEffect V ExceptionPtr)}
    {p : Bool} (i : Nat) (h : p = true) : unchunkedExecute f p shape i = f i := by
  simp only [unchunkedExecute, h]
  simp

theorem unchunkedExecute_of_not_parallel {f : Nat → List (ProxyEffect V ExceptionPtr)}
    {p : Bool} {shape : Nat} (i : Nat) (h : p = false) :
    unchunkedExecute f p shape i = (List.range shape).flatMap f := by
  simp only [unchunkedExecute, h]
  simp

@[simp] theorem unchunkedExecute_zero_shape {f : Nat → List (ProxyEffect V ExceptionPtr)}
    {p : Bool} (h : p = false) (i : Nat) : unchunkedExecute f p 0 i = [] := by
  simp only [unchunkedExecute, h]
  simp

/-- The bulk proxy passed to the backend by the `bulk_chunked`
customization: a proxy for `rcvr` whose `execute(i, j)` runs
`chunkedExecute f p shape i j` ([exec.par.scheduler]/11). -/
def chunkedProxyFor (rcvr : Receiver Rcvr V) (f : Nat → Nat → List (ProxyEffect V ExceptionPtr))
    (p : Bool) (shape : Nat) : BulkItemReceiverProxy V ExceptionPtr :=
  { proxyFor rcvr with execute := fun i j => chunkedExecute f p shape i j }

theorem chunkedProxyFor_isProxyFor (rcvr : Receiver Rcvr V)
    (f : Nat → Nat → List (ProxyEffect V ExceptionPtr)) (p : Bool) (shape : Nat) :
    IsProxyFor (chunkedProxyFor rcvr f p shape).toReceiverProxy rcvr :=
  ⟨rfl, fun _ => rfl, rfl⟩

/-- Effects of the `transform_sender` result when started with `rcvr`: on a
successful completion of `child` the backend's `schedule_bulk_chunked` or
`schedule_bulk_unchunked` is called with the bulk proxy and `p ? shape : 1`;
other completions are forwarded unchanged ([exec.par.scheduler]/11-12). -/
def parallelDomainOutcome (k : BulkKind) (implFlag : Nat → Bool) (sndr : BulkSender Sndr)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr)
    (c : Completion V ExceptionPtr) : ScheduleOutcome V :=
  match c with
  | .value _ =>
    .backend
      (match k with
        | .chunked =>
          (chunkedProxyFor rcvr (fun i j => [.call i j]) (parallelismFlag implFlag sndr.policy)
            sndr.shape).toReceiverProxy
        | .unchunked => proxyFor rcvr)
      s
  | c => .forwarded c

/-! ### `get_parallel_scheduler()` ([exec.par.scheduler]/13) -/

/-- The outcome of `get_parallel_scheduler()`: a scheduler, or
`terminate()` when `query_parallel_scheduler_backend()` returns null. -/
inductive GetParallelSchedulerResult (V : Type) where
  /-- A `parallel_scheduler` object associated with the backend. -/
  | scheduler (sch : ParallelScheduler V)
  /-- `terminate()` was called. -/
  | terminated

/-- [exec.par.scheduler]/13: if `eb == nullptr`, calls `terminate`;
otherwise returns a `parallel_scheduler` object associated with `eb`. -/
def getParallelScheduler (eb : SharedPtr (ParallelSchedulerBackend V)) :
    GetParallelSchedulerResult V :=
  if eb.isNull then .terminated else .scheduler ⟨eb⟩

theorem getParallelScheduler_null {eb : SharedPtr (ParallelSchedulerBackend V)}
    (h : eb.isNull = true) : getParallelScheduler eb = .terminated := by
  simp only [getParallelScheduler, h]
  simp

theorem getParallel_scheduler_of_not_null {eb : SharedPtr (ParallelSchedulerBackend V)}
    (h : eb.isNull = false) (R : Type) : ∃ sch, getParallelScheduler eb = .scheduler sch ∧
      sch.toScheduler R = ⟨eb.owner, Env.empty⟩ := by
  refine ⟨⟨eb⟩, ?_, rfl⟩
  simp only [getParallelScheduler, h]
  simp

/-! ## `receiver_proxy` and `try_query` ([exec.parschedrepl.recvproxy]) -/

/-- [exec.parschedrepl.recvproxy]/1: the protected pure virtual
`query-env()` of `receiver_proxy` gives access to the environment of the
receiver represented by the proxy; `try_query` is built on it. -/
structure ReceiverProxyEnv (R : Type) where
  /-- The environment of the represented receiver. -/
  env : Env R

/-- The type `inplace_stop_token`. -/
def inplaceStopTokenType : QualType := ⟨CV.none, .class_ ⟨0⟩⟩

/-- `P` is a cv-unqualified non-array object type ([exec.parschedrepl.recvproxy]/2,
*Mandates*). -/
def TryQueryMandatesResultType (P : QualType) : Prop :=
  P.cv = CV.none ∧ P.ty.isArray = false ∧ P.ty.isObjectType = true

theorem TryQueryMandatesResultType_inplaceStopToken :
    TryQueryMandatesResultType inplaceStopTokenType := by
  exact ⟨rfl, rfl, rfl⟩

/-- The implementation-defined sets of [exec.parschedrepl.recvproxy]/2: the
supported queries and the supported result types of each query. -/
structure TryQuerySupport where
  /-- The implementation-defined set of supported queries. -/
  supportedQueries : List Query
  /-- The implementation-defined set of supported result types for a query. -/
  IsSupportedResultType : Query → QualType → Prop

open Classical in
/-- [exec.parschedrepl.recvproxy]/3: `optional<P> try_query(Query q) const
noexcept` returns `nullopt` if `Query` is not a supported query, `P` is not a
supported result type for `Query`, or `q(env)` is not well-formed; otherwise
`q(env)` if it has type `cv P` (as decided by the Boolean type equality
`sameType`), and an implementation-defined value otherwise. -/
noncomputable def tryQuery [BEq R] (support : TryQuerySupport) (env : Env R) (typeOf : R → QualType)
    (sameType : QualType → QualType → Bool) (implReturn : R → QualType → Option R)
    (P : QualType) (q : Query) : Option R :=
  if q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P then
    match env.query q with
    | none => none
    | some v => if sameType (typeOf v).removeCV P then some v else implReturn v P
  else none

theorem tryQuery_unsupportedQuery [BEq R] (support : TryQuerySupport) (env : Env R)
    (typeOf : R → QualType) (sameType : QualType → QualType → Bool)
    (implReturn : R → QualType → Option R) (P : QualType) (q : Query)
    (h : q ∉ support.supportedQueries) : tryQuery support env typeOf sameType implReturn P q = none := by
  simp only [tryQuery]
  have hn : ¬(q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P) :=
    fun hm => h hm.1
  simp [hn]

theorem tryQuery_unsupportedResultType [BEq R] (support : TryQuerySupport) (env : Env R)
    (typeOf : R → QualType) (sameType : QualType → QualType → Bool)
    (implReturn : R → QualType → Option R) (P : QualType) (q : Query)
    (hP : ¬ support.IsSupportedResultType q P) :
    tryQuery support env typeOf sameType implReturn P q = none := by
  simp only [tryQuery]
  have hn : ¬(q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P) :=
    fun hm => hP hm.2
  simp [hn]

/-- If `q(env)` is not well-formed the result is `nullopt`. -/
theorem tryQuery_not_wellFormed [BEq R] (support : TryQuerySupport) (env : Env R)
    (typeOf : R → QualType) (sameType : QualType → QualType → Bool)
    (implReturn : R → QualType → Option R) (P : QualType) (q : Query)
    (h : q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P)
    (hw : env.query q = none) : tryQuery support env typeOf sameType implReturn P q = none := by
  simp [tryQuery, h, hw]

/-- Otherwise, if `q(env)` has type `cv P` the result is `q(env)`. -/
theorem tryQuery_exactType [BEq R] (support : TryQuerySupport) (env : Env R)
    (typeOf : R → QualType) (sameType : QualType → QualType → Bool)
    (implReturn : R → QualType → Option R) (P : QualType) (q : Query)
    (h : q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P)
    (v : R) (hv : env.query q = some v) (ht : sameType (typeOf v).removeCV P = true) :
    tryQuery support env typeOf sameType implReturn P q = some v := by
  simp [tryQuery, h, hv, ht]

/-- Otherwise the result is the implementation-defined value. -/
theorem tryQuery_implDefined [BEq R] (support : TryQuerySupport) (env : Env R)
    (typeOf : R → QualType) (sameType : QualType → QualType → Bool)
    (implReturn : R → QualType → Option R) (P : QualType) (q : Query)
    (h : q ∈ support.supportedQueries ∧ support.IsSupportedResultType q P)
    (v : R) (hv : env.query q = some v) (ht : sameType (typeOf v).removeCV P = false) :
    tryQuery support env typeOf sameType implReturn P q = implReturn v P := by
  simp [tryQuery, h, hv, ht]

/-- [exec.parschedrepl.recvproxy]/4 (*Remarks*): `get_stop_token_t` is in the
set of supported queries and `inplace_stop_token` is a supported result type
for it. -/
structure TryQuerySupport.Mandated (support : TryQuerySupport) : Prop where
  /-- `get_stop_token_t` is supported. -/
  stopTokenSupported : Query.getStopToken ∈ support.supportedQueries
  /-- `inplace_stop_token` is a supported result type of `get_stop_token_t`. -/
  inplaceStopTokenSupported : support.IsSupportedResultType Query.getStopToken inplaceStopTokenType

/-- [exec.parschedrepl.recvproxy]/5 (*Recommended*): until one of
`set_value`, `set_error` or `set_stopped` is called on `*this`, all calls to
`try_query` for `inplace_stop_token` return equivalent objects, represented
here by the same object `t` at every step before the first completion. -/
def StableStopTokenQueries [BEq R] (support : TryQuerySupport) (env : Env R) (typeOf : R → QualType)
    (sameType : QualType → QualType → Bool) (implReturn : R → QualType → Option R)
    (trace : List (ProxyEffect V ExceptionPtr)) : Prop :=
  ∃ t : R, ∀ n, n < (firstCompletion trace).getD 0 →
    tryQuery support env typeOf sameType implReturn inplaceStopTokenType Query.getStopToken = some t

/-! ## `query_parallel_scheduler_backend()` ([exec.parschedrepl.query]) -/

/-- The most-derived object `o` of which a backend is a base-class
subobject, together with the `shared_ptr p` returned by the query. -/
structure BackendObject (V : Type) where
  /-- Identity of the most derived object `o`. -/
  id : Nat
  /-- `p.get()`: points to the `parallel_scheduler_backend` base class
  subobject of `o`. -/
  backend : SharedPtr (ParallelSchedulerBackend V)

/-- An object is within its lifetime. -/
def WithinLifetime (alive : List Nat) (o : BackendObject V) : Prop := o.id ∈ alive

/-- [exec.parschedrepl.query]/1-2: `query_parallel_scheduler_backend()` returns
`p` such that `p.get()` points to a `parallel_scheduler_backend` that is a
base class subobject of some most derived object `o` within its lifetime, and
`o`'s lifetime does not end as long as there exists a `shared_ptr q` within
its lifetime with `q.owner_equal(p)`. -/
structure BackendQueryResult (V : Type) where
  /-- The object `o`. -/
  object : BackendObject V
  /-- `p`, whose `get()` points to `o`'s backend subobject. -/
  p : SharedPtr (ParallelSchedulerBackend V)
  /-- `p.get()` points to the base class subobject of `o`. -/
  pointsTo : p.ptr = object.backend.ptr
  /-- While some `shared_ptr q` within its lifetime has `q.owner_equal(p)`,
  `o` is within its lifetime. -/
  lifetime : ∀ (alive : List Nat) (live : List (SharedPtr (ParallelSchedulerBackend V)))
    (q : SharedPtr (ParallelSchedulerBackend V)), q ∈ live → q.ownerEqual p = true →
    WithinLifetime alive object

/-- The result's backend is the object's backend subobject. -/
theorem BackendQueryResult.backend_eq (r : BackendQueryResult V) :
    r.p.ptr = r.object.backend.ptr := r.pointsTo

/-- [exec.parschedrepl.query]/3: the function is replaceable. -/
def queryParallelSchedulerBackendIsReplaceable : Bool := true

/-! ## `parallel_scheduler_backend` ([exec.parschedrepl.psb]) -/

/-- A lifetime or storage duration, as an interval of steps. -/
structure Duration where
  /-- Begin of the lifetime. -/
  start : Nat
  /-- End of the lifetime. -/
  stop : Nat
  deriving Repr

/-- [exec.parschedrepl.psb]/1, [exec.parschedrepl.psb]/4, [exec.parschedrepl.psb]/7 (*Expects*): the ends of the lifetime of
`*this`, of `r` and of the storage `s` all happen after the beginning of
the evaluation of the first completion operation on `r`. -/
def LifetimesOutlastCompletion (self r s : Duration)
    (trace : List (ProxyEffect V ExceptionPtr)) : Prop :=
  match firstCompletion trace with
  | none => True
  | some k => k < self.stop ∧ k < r.stop ∧ k < s.stop

/-- The trace contains exactly one completion operation. -/
def ExactlyOneCompletion (trace : List (ProxyEffect V ExceptionPtr)) : Prop :=
  ∃ c, trace.filter (fun e => !e.isCall) = [.complete c]

/-- [exec.parschedrepl.psb]/2 (*Effects*): one of `r.set_value()`,
`r.set_error(eptr)` or `r.set_stopped()` is evaluated, and any
`r.set_value()` happens on an execution agent of the execution context
represented by `*this`; `onAgentOfContext` says which calls are. -/
structure ScheduleContract (V : Type) where
  /-- Which calls happen on an execution agent of the context. -/
  onAgentOfContext : ProxyEffect V ExceptionPtr → Prop
  /-- Exactly one of the three completion operations is evaluated. -/
  oneCompletion : ∀ trace : List (ProxyEffect V ExceptionPtr),
    ExactlyOneCompletion trace
  /-- Any `r.set_value()` happens on an agent of the context. -/
  setValueOnContext : ∀ trace : List (ProxyEffect V ExceptionPtr),
    (.complete (.value none) : ProxyEffect V ExceptionPtr) ∈ trace →
      onAgentOfContext (.complete (.value none))

/-- [exec.parschedrepl.psb]/3, [exec.parschedrepl.psb]/6, [exec.parschedrepl.psb]/9 (*Remarks*): the storage `s` may be used
by `*this` as temporary storage for the duration of the operation; here: the
storage is valid until the proxy's first completion. -/
def StorageMayBeUsed (s : PreallocatedStorage V ExceptionPtr)
    (trace : List (ProxyEffect V ExceptionPtr)) : Prop :=
  ∀ n, (match firstCompletion trace with
    | none => True
    | some k => n < k) → s.validAt trace n

theorem StorageMayBeUsed_of_storage (s : PreallocatedStorage V ExceptionPtr)
    (trace : List (ProxyEffect V ExceptionPtr)) : StorageMayBeUsed s trace := by
  intro n h
  simpa only [PreallocatedStorage.validAt_iff] using h

/-- The chunk `execute(b, e)` covers index `i`: `b ≤ i < e`. -/
def ChunkCovers (b e i : Nat) : Prop := b ≤ i ∧ i < e

/-- The `execute(b, e)` calls of the trace that cover index `i`. -/
def coveringCalls (i : Nat) (trace : List (ProxyEffect V ExceptionPtr)) :
    List (ProxyEffect V ExceptionPtr) :=
  trace.filter (fun e => match e with
    | .call b e => decide (b ≤ i ∧ i < e) = true
    | _ => false)

/-- [exec.parschedrepl.psb]/5 (*Effects*): the chunked contract, where
`onAgent e` says that the call `e` happens on an execution agent of the
execution context represented by `*this`. -/
structure ChunkedContract (onAgent : ProxyEffect V ExceptionPtr → Prop)
    (n : Nat) (trace : List (ProxyEffect V ExceptionPtr)) : Prop where
  /-- Eventually one completion operation. -/
  eventually : ∃ c, (.complete c : ProxyEffect V ExceptionPtr) ∈ trace
  /-- `execute(b, e)` is only called with `b, e` in `[0, n)` and `b < e`. -/
  ranges : ∀ b e, (.call b e : ProxyEffect V ExceptionPtr) ∈ trace → b < n ∧ e ≤ n ∧ b < e
  /-- For each `i` in `[0, n)` there is at most one covering `execute(b, e)`. -/
  atMostOne : ∀ i, i < n → (coveringCalls i trace).length ≤ 1
  /-- If `set_value()` is called, each `i` in `[0, n)` is covered exactly once. -/
  exactlyOne : (.complete (.value none) : ProxyEffect V ExceptionPtr) ∈ trace →
    ∀ i, i < n → (coveringCalls i trace).length = 1
  /-- All `execute` calls happen before the completion operation: the trace
  consists of the calls followed by the single completion. -/
  before : ∃ c rest, trace = rest ++ [.complete c] ∧ rest.all (fun e => e.isCall)
  /-- All `execute` and `set_value()` calls are made on agents of the context. -/
  onContext : ∀ e ∈ trace, e.isCall = true ∨ e = .complete (.value none) → onAgent e

/-- [exec.parschedrepl.psb]/8 (*Effects*): the unchunked contract; `execute`
is only called as `execute(i, i + 1)`. -/
def UnchunkedContract (onAgent : ProxyEffect V ExceptionPtr → Prop)
    (n : Nat) (trace : List (ProxyEffect V ExceptionPtr)) : Prop :=
  ChunkedContract onAgent n trace ∧
    ∀ b e, (.call b e : ProxyEffect V ExceptionPtr) ∈ trace → b < n ∧ e = b + 1

/-- A trace that executes each item `i < n` of a chunked operation as
`execute(i, i + 1)` and then completes with `set_value()`. -/
def chunkedTrace (n : Nat) : List (ProxyEffect Unit ExceptionPtr) :=
  (List.range n).flatMap (fun i => [.call i (i + 1)]) ++ [.complete (.value none)]

theorem chunkedTrace_mem {n : Nat} {e : ProxyEffect Unit ExceptionPtr}
    (h : e ∈ chunkedTrace n) : (∃ i, i < n ∧ e = .call i (i + 1)) ∨ e = .complete (.value none) := by
  simp only [chunkedTrace, List.mem_append, List.mem_flatMap, List.mem_singleton] at h
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := h
    exact Or.inl ⟨i, List.mem_range.mp hi, rfl⟩
  · exact Or.inr h

/-- The example trace satisfies the range and exact-coverage requirements of
the chunked contract. -/
theorem chunkedTrace_ranges {n : Nat} :
    ∀ b e, (.call b e : ProxyEffect Unit ExceptionPtr) ∈ chunkedTrace n →
      b < n ∧ e ≤ n ∧ b < e := by
  intro b e h
  rcases chunkedTrace_mem h with ⟨i, hi, he⟩ | h
  · injection he with hb he
    subst he
    subst hb
    exact ⟨hi, by omega, by omega⟩
  · simp at h

theorem chunkedTrace_completes {n : Nat} :
    (.complete (.value none) : ProxyEffect Unit ExceptionPtr) ∈ chunkedTrace n := by
  simp [chunkedTrace]

/-- The example trace satisfies the `before` requirement: every `execute`
call precedes the completion. -/
theorem chunkedTrace_before (n : Nat) :
    ∃ c rest, chunkedTrace n = rest ++ [.complete c] ∧ rest.all (fun e => e.isCall) := by
  refine ⟨.value none, (List.range n).flatMap (fun i => [.call i (i + 1)]), rfl, ?_⟩
  rw [List.all_eq_true]
  intro e he
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp he
  obtain rfl := List.mem_singleton.mp ha
  rfl

end CppStd.Exec.Part04
