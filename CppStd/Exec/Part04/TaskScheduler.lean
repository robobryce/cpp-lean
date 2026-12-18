import CppStd.Exec.Part04.Proxies

/-!
# [exec.task.scheduler] `execution::task_scheduler`
-/

namespace CppStd.Exec.Part04

/-! ### State and `SCHED` ([exec.task.scheduler]/1) -/

/-- The object `SCHED(s)` pointed to by the pointer owned by `s.sch_`:
a scheduler wrapped by `backend-for<remove_cvref_t<Sch>>`. `kind` identifies
the wrapped scheduler's type (needed by `operator==(task_scheduler, Sch)`). -/
structure SchedBackend (R V : Type) where
  /-- Type identity of the wrapped scheduler `Sch`. -/
  kind : Nat
  /-- The wrapped scheduler `sched_`. -/
  sched : Scheduler R
  /-- The `backend-for<Sch>` object: its three overrides ([exec.task.scheduler]/10-12). -/
  backend : ParallelSchedulerBackend V

/-- `task_scheduler` ([exec.task.scheduler]/1): `sch_`, a shared pointer to
the backend. -/
structure TaskScheduler (R V : Type) where
  /-- `sch_`. -/
  sch_ : SharedPtr (SchedBackend R V)

/-- `SCHED(s)`: the object pointed to by `s.sch_`. -/
def TaskScheduler.SCHED (s : TaskScheduler R V) : SchedBackend R V := s.sch_.ptr

/-- `get_forward_progress_guarantee(s)` is equivalent to
`get_forward_progress_guarantee(SCHED(s))`. -/
def TaskScheduler.forwardProgress (progressOf : Scheduler R → ForwardProgressGuarantee)
    (s : TaskScheduler R V) : ForwardProgressGuarantee :=
  progressOf s.SCHED.sched

/-- `get_completion_domain<set_value_t>(s)` is `task_scheduler::ts-domain()`. -/
def TaskScheduler.completionDomain (_s : TaskScheduler R V) : Unit := ()

/-! ### Constructors ([exec.task.scheduler]/2) -/

/-- `task_scheduler(Sch&& sch, Allocator alloc = {})` ([exec.task.scheduler]/2-3):
Mandates: `Sch` satisfies `infallible-scheduler<env<>>`; effects: initializes
`sch_` with `allocate_shared<backend-for<remove_cvref_t<Sch>>>(alloc,
std::forward<Sch>(sch))`, which is well-formed iff `Sch` is infallible. -/
def TaskScheduler.construct (infallible : Bool) (kind : Nat) (sched : Scheduler R)
    (backend : ParallelSchedulerBackend V) : Conformance × TaskScheduler R V :=
  if infallible then (.wellFormed, ⟨⟨1, ⟨kind, sched, backend⟩⟩⟩)
  else (.illFormed, ⟨⟨1, ⟨kind, sched, backend⟩⟩⟩)

/-- The constructed scheduler wraps `sch`. -/
theorem TaskScheduler.construct_SCHED (infallible : Bool) (kind : Nat) (sched : Scheduler R)
    (backend : ParallelSchedulerBackend V) :
    ((TaskScheduler.construct infallible kind sched backend).2).SCHED = ⟨kind, sched, backend⟩ := by
  simp only [TaskScheduler.construct, TaskScheduler.SCHED]
  split <;> rfl

/-- The construction is well-formed iff `Sch` is an infallible scheduler. -/
theorem TaskScheduler.construct_conformance (infallible : Bool) (kind : Nat)
    (sched : Scheduler R) (backend : ParallelSchedulerBackend V) :
    (TaskScheduler.construct infallible kind sched backend).1 = .wellFormed ↔ infallible = true := by
  simp only [TaskScheduler.construct]
  split <;> simp_all

/-- Any allocations performed by calls on `*this` use a copy of `alloc`
([exec.task.scheduler]/5, remarks): the allocator is carried by the backend.
Recommended ([exec.task.scheduler]/4): implementations should avoid dynamic
allocation for small scheduler objects; this is left to the implementation. -/
structure BackendAllocator where
  /-- Identity of the allocator value. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Allocations on `*this` are performed with a copy of the allocator the
scheduler was constructed with. -/
def TaskScheduler.allocatesWith (a : BackendAllocator) (_s : TaskScheduler R V) :
    BackendAllocator := a

/-! ### Equality ([exec.task.scheduler]/6-8) -/

/-- `operator==(lhs, rhs)`: `return lhs == SCHED(rhs);` — two task schedulers
are equal iff their backends hold equal schedulers. -/
def TaskScheduler.eq (lhs rhs : TaskScheduler R V) : Bool :=
  lhs.SCHED.sched.resource == rhs.SCHED.sched.resource

/-- `operator==(lhs, rhs : Sch)`: `false` if the type of `SCHED(lhs)` is not
`Sch`, otherwise `SCHED(lhs) == rhs`. -/
def TaskScheduler.eqScheduler (lhs : TaskScheduler R V) (kindOfSch : Nat)
    (rhs : Scheduler R) : Bool :=
  if lhs.SCHED.kind = kindOfSch then lhs.SCHED.sched.resource == rhs.resource else false

theorem eqScheduler_false_of_other_kind (lhs : TaskScheduler R V) (kindOfSch : Nat)
    (rhs : Scheduler R) (h : lhs.SCHED.kind ≠ kindOfSch) :
    lhs.eqScheduler kindOfSch rhs = false := by
  simp [TaskScheduler.eqScheduler, h]

theorem eqScheduler_eq_of_same_kind (lhs : TaskScheduler R V) (kindOfSch : Nat)
    (rhs : Scheduler R) (h : lhs.SCHED.kind = kindOfSch) :
    lhs.eqScheduler kindOfSch rhs = (lhs.SCHED.sched.resource == rhs.resource) := by
  simp [TaskScheduler.eqScheduler, h]

/-- `operator==` is an equivalence on `task_scheduler` objects (required of
`scheduler` equality, [exec.sched.general]). -/
theorem TaskScheduler.eq_refl (s : TaskScheduler R V) : s.eq s = true := by
  simp [TaskScheduler.eq]

theorem TaskScheduler.eq_symm (a b : TaskScheduler R V) : a.eq b = b.eq a := by
  simp only [TaskScheduler.eq]
  exact Bool.beq_comm

theorem TaskScheduler.eq_trans (a b c : TaskScheduler R V) (hab : a.eq b = true)
    (hbc : b.eq c = true) : a.eq c = true := by
  simp only [TaskScheduler.eq, beq_iff_eq] at *
  rw [hab, hbc]

/-! ### Chunk arithmetic of `schedule_bulk_chunked` ([exec.task.scheduler]/11) -/

/-- `chunk_size`, an integer less than or equal to `shape`. -/
structure Chunking where
  /-- `shape`. -/
  shape : Nat
  /-- `chunk_size`. -/
  chunkSize : Nat
  /-- `chunk_size <= shape`. -/
  chunkSize_le : chunkSize ≤ shape
  deriving Repr

/-- `num_chunks = (shape + chunk_size - 1) / chunk_size`, the number of chunks
needed to cover `[0, shape)` (zero when there is no chunking). -/
def Chunking.numChunks (c : Chunking) : Nat :=
  if c.chunkSize = 0 then 0 else (c.shape + c.chunkSize - 1) / c.chunkSize

/-- Begin of chunk `i`: `i * chunk_size`. -/
def Chunking.begin (c : Chunking) (i : Nat) : Nat := i * c.chunkSize

/-- End of chunk `i`: the lesser of `(i + 1) * chunk_size` and `shape`. -/
def Chunking.end (c : Chunking) (i : Nat) : Nat :=
  min (i * c.chunkSize + c.chunkSize) c.shape

/-- Chunk `i` is `[begin i, end i)`. -/
def Chunking.contains (c : Chunking) (i k : Nat) : Prop :=
  c.begin i ≤ k ∧ k < c.end i

/-- For a nondegenerate chunking every index below `shape` lies in a chunk. -/
theorem Chunking.cover (c : Chunking) (hcs : c.chunkSize ≥ 1) (k : Nat) (hk : k < c.shape) :
    ∃ i, i < c.numChunks ∧ c.contains i k := by
  refine ⟨k / c.chunkSize, ?_, ?_, ?_⟩
  · have h1 := (Nat.div_add_mod k c.chunkSize).symm
    have h2 : k % c.chunkSize < c.chunkSize := Nat.mod_lt _ hcs
    rw [Nat.mul_comm] at h1
    have hk : k ≤ c.shape - 1 := by omega
    have h3 : k / c.chunkSize ≤ (c.shape - 1) / c.chunkSize := Nat.div_le_div_right hk
    have h4 : (c.shape - 1 + c.chunkSize) / c.chunkSize = (c.shape - 1) / c.chunkSize + 1 :=
      Nat.add_div_right _ hcs
    simp only [Chunking.numChunks, Nat.ne_of_gt hcs, ite_false]
    rw [show c.shape + c.chunkSize - 1 = c.shape - 1 + c.chunkSize by omega, h4]
    omega
  · have h1 := (Nat.div_add_mod k c.chunkSize).symm
    rw [Nat.mul_comm] at h1
    have h2 : k % c.chunkSize < c.chunkSize := Nat.mod_lt _ hcs
    exact Nat.le_div_iff_mul_le hcs |>.mp (by omega)
  · have h1 := (Nat.div_add_mod k c.chunkSize).symm
    rw [Nat.mul_comm] at h1
    have h2 : k % c.chunkSize < c.chunkSize := Nat.mod_lt _ hcs
    have : k / c.chunkSize < k / c.chunkSize + 1 := Nat.lt_succ_self _
    have := (Nat.div_lt_iff_lt_mul hcs).mp this
    rw [Nat.succ_mul] at this
    simp only [Chunking.end]
    omega

/-- No index lies in two different chunks: the chunk containing `k` is unique. -/
theorem Chunking.unique (c : Chunking) (hcs : c.chunkSize ≥ 1) (i j k : Nat)
    (hi : c.contains i k) (hj : c.contains j k) : i = j := by
  simp only [Chunking.end, Chunking.contains] at hi hj
  have le1 : i ≤ k / c.chunkSize := (Nat.le_div_iff_mul_le hcs).mpr hi.1
  have e2 : k < (j + 1) * c.chunkSize := by rw [Nat.succ_mul]; omega
  have lt2 : k / c.chunkSize < j + 1 := (Nat.div_lt_iff_lt_mul hcs).mpr e2
  have le2 : j ≤ k / c.chunkSize := (Nat.le_div_iff_mul_le hcs).mpr hj.1
  have e1 : k < (i + 1) * c.chunkSize := by rw [Nat.succ_mul]; omega
  have lt1 : k / c.chunkSize < i + 1 := (Nat.div_lt_iff_lt_mul hcs).mpr e1
  omega

/-- Every chunk of a nondegenerate chunking is nonempty and within `[0, shape)`. -/
theorem Chunking.begin_lt_end (c : Chunking) (hcs : c.chunkSize ≥ 1) (hsh : c.shape ≥ 1)
    (i : Nat) (hi : i < c.numChunks) : c.begin i < c.end i := by
  simp only [Chunking.numChunks, Nat.ne_of_gt hcs, ite_false] at hi
  have h4 : (c.shape - 1 + c.chunkSize) / c.chunkSize = (c.shape - 1) / c.chunkSize + 1 :=
    Nat.add_div_right _ hcs
  rw [show c.shape + c.chunkSize - 1 = c.shape - 1 + c.chunkSize by omega, h4] at hi
  have : i ≤ (c.shape - 1) / c.chunkSize := by omega
  have := (Nat.le_div_iff_mul_le hcs).mp this
  simp only [Chunking.begin, Chunking.end]
  omega

/-- `end i ≤ shape` always. -/
theorem Chunking.end_le_shape (c : Chunking) (i : Nat) : c.end i ≤ c.shape := by
  simp [Chunking.end]
  omega

/-- The chunks of a nondegenerate chunking cover `[0, shape)` without gaps:
every index is in at least one chunk. -/
theorem Chunking.cover_all (c : Chunking) (hcs : c.chunkSize ≥ 1) :
    ∀ k < c.shape, ∃ i, i < c.numChunks ∧ c.contains i k :=
  fun k hk => c.cover hcs k hk

/-- With `shape = 0` there are no chunks to run. -/
theorem Chunking.numChunks_zero_shape (c : Chunking) (hcs : c.chunkSize ≥ 1)
    (h : c.shape = 0) : c.numChunks = 0 := by
  simp only [Chunking.numChunks, Nat.ne_of_gt hcs, ite_false, h]
  rw [show 0 + c.chunkSize - 1 = c.chunkSize - 1 by omega, Nat.div_eq_of_lt (by omega)]

/-! ### `backend-for<Sch>` ([exec.task.scheduler]/9-12) -/

/-- The work a `backend-for` override connects to the wrapped receiver. -/
inductive BackendForWork where
  /-- `connect(schedule(sched_), WRAP-RCVR(r))`. -/
  | scheduled
  /-- `connect(bulk(just-sndr-like, par, n, fn), WRAP-RCVR(r))`. -/
  | bulk (n : Nat) (fn : Nat → Nat × Nat)

/-- Steps performed by a `backend-for` override: connect, then start. -/
inductive BackendForEvent where
  /-- `connect(...)`. -/
  | connect
  /-- `start(os)`. -/
  | start
  deriving Repr, DecidableEq

/-- The trace of one backend call: the work connected and the events, in order. -/
structure BackendForTrace where
  /-- The work. -/
  work : BackendForWork
  /-- Connect then start. -/
  events : List BackendForEvent

/-- `schedule(receiver_proxy& r, span<byte> s)` ([exec.task.scheduler]/10):
constructs `os` with `connect(schedule(sched_), WRAP-RCVR(r))` and calls
`start(os)`. -/
def backendForSchedule (_b : ParallelSchedulerBackend V) (_r : ReceiverProxy V ExceptionPtr)
    (_s : PreallocatedStorage V ExceptionPtr) : BackendForTrace :=
  ⟨.scheduled, [.connect, .start]⟩

/-- `schedule_bulk_chunked(shape, r, s)` ([exec.task.scheduler]/11): with
`chunk_size <= shape`, `num_chunks = (shape + chunk_size - 1) / chunk_size` and
`fn(i)` calling `r.execute(i * chunk_size, min((i + 1) * chunk_size, shape))`. -/
def backendForBulkChunked (c : Chunking) (_b : ParallelSchedulerBackend V)
    (_r : BulkItemReceiverProxy V ExceptionPtr)
    (_s : PreallocatedStorage V ExceptionPtr) : BackendForTrace :=
  ⟨.bulk c.numChunks (fun i => (i * c.chunkSize, min (i * c.chunkSize + c.chunkSize) c.shape)),
    [.connect, .start]⟩

/-- `schedule_bulk_unchunked(shape, r, s)` ([exec.task.scheduler]/12): `fn(i)`
is `r.execute(i, i + 1)`. -/
def backendForBulkUnchunked (shape : Nat) (_b : ParallelSchedulerBackend V)
    (_r : BulkItemReceiverProxy V ExceptionPtr)
    (_s : PreallocatedStorage V ExceptionPtr) : BackendForTrace :=
  ⟨.bulk shape (fun i => (i, i + 1)), [.connect, .start]⟩

/-- Each override connects and then starts exactly once. -/
theorem backendFor_events_schedule (b : ParallelSchedulerBackend V) (r : ReceiverProxy V ExceptionPtr)
    (s : PreallocatedStorage V ExceptionPtr) :
    (backendForSchedule b r s).events = [.connect, .start] := rfl

theorem backendFor_events_chunked (c : Chunking) (b : ParallelSchedulerBackend V)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    (backendForBulkChunked c b r s).events = [.connect, .start] := rfl

theorem backendFor_events_unchunked (shape : Nat) (b : ParallelSchedulerBackend V)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    (backendForBulkUnchunked shape b r s).events = [.connect, .start] := rfl

/-- The chunked override runs `num_chunks` chunks whose callable executes
`[i * chunk_size, min((i + 1) * chunk_size, shape))`. -/
theorem backendForBulkChunked_work (c : Chunking) (b : ParallelSchedulerBackend V)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    (backendForBulkChunked c b r s).work = .bulk c.numChunks (fun i =>
      (c.begin i, c.end i)) := rfl

/-- The unchunked override runs `shape` single-index chunks. -/
theorem backendForBulkUnchunked_work (shape : Nat) (b : ParallelSchedulerBackend V)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    (backendForBulkUnchunked shape b r s).work =
      .bulk shape (fun i => (i, i + 1)) := rfl

/-- In the unchunked override each chunk is `[i, i + 1)`. -/
theorem backendForBulkUnchunked_pair (_shape : Nat) (i : Nat) :
    (fun i => (i, i + 1)) i = (i, i + 1) := rfl

/-- In the chunked override the chunk index pair of `i` is within `[0, shape]`
and nondegenerate for `i < num_chunks`. -/
theorem backendForBulkChunked_bounds (c : Chunking) (hcs : c.chunkSize ≥ 1)
    (hsh : c.shape ≥ 1) (i : Nat) (hi : i < c.numChunks) :
    (fun i => (c.begin i, c.end i)) i = (c.begin i, c.end i) ∧
      c.begin i < c.end i ∧ c.end i ≤ c.shape :=
  ⟨rfl, c.begin_lt_end hcs hsh i hi, c.end_le_shape i⟩

/-! ### `schedule()` ([exec.task.scheduler]/13) -/

/-- The sender `ts-sndr` returned by `task_scheduler::schedule()`: a prvalue
modeling `sender`. -/
structure TsSender (R V : Type) where
  /-- `get_completion_scheduler<set_value_t>(get_env(ts-sndr))` is `*this`. -/
  sch : TaskScheduler R V

/-- The completion scheduler of `ts-sndr` is the `*this` it came from. -/
def TsSender.completionScheduler (t : TsSender R V) : TaskScheduler R V := t.sch

/-- `get_completion_domain<set_value_t>(get_env(ts-sndr))` is `ts-domain()`. -/
def TsSender.domain (_t : TsSender R V) : Unit := ()

/-- `completion_signatures_of_t<decltype(ts-sndr), E>` is
`completion_signatures<set_value_t()>` if `unstoppable_token<stop_token_of_t<E>>`
is `true`, and `completion_signatures<set_value_t(), set_stopped_t()>`
otherwise. -/
def TsSender.signatures (V E : Type) (unstoppable : Bool) : CompletionSignatures V E :=
  if unstoppable then setValueSig V E else setValueStoppedSigs V E

theorem TsSender.signatures_unstoppable (E : Type) :
    TsSender.signatures V E true = setValueSig V E := by
  simp [TsSender.signatures]

theorem TsSender.signatures_stoppable (E : Type) :
    TsSender.signatures V E false = setValueStoppedSigs V E := by
  simp [TsSender.signatures]

/-- A value completion is always among the signatures. -/
theorem TsSender_value_mem (V E : Type) (unstoppable : Bool) :
    CompSig.value (V := V) none ∈ TsSender.signatures V E unstoppable := by
  simp only [TsSender.signatures]
  split
  · simp [setValueSig]
  · simp [setValueStoppedSigs]

/-- If `rcvr` is connected to `ts-sndr` and the operation state is started,
`sch_->schedule(r, s)` is called where `r` is a proxy for `rcvr` with base
`receiver_proxy` and `s` is preallocated backend storage for `r`. -/
def TsSender.start (t : TsSender R V) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) : List (ProxyEffect V ExceptionPtr) :=
  t.sch.SCHED.backend.schedule (proxyFor rcvr) s

/-- Starting the operation state calls `schedule` on the backend owned by
`sch_` with a proxy for `rcvr`. -/
theorem TsSender.start_eq (t : TsSender R V) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) :
    t.start rcvr s = t.sch.SCHED.backend.schedule (proxyFor rcvr) s := rfl

/-! ### `ts-domain::transform_sender` ([exec.task.scheduler]/14-15) -/

/-- The constraints on `ts-domain::transform_sender` ([exec.task.scheduler]/14):
`sender_in<BulkSndr, Env>`, `auto(std::forward<BulkSndr>(bulk_sndr))` well-formed,
and the sender is `bulk_chunked` or `bulk_unchunked`. -/
structure TsTransformConstraints (BulkSndr EnvT : Type) where
  /-- `sender_in<BulkSndr, Env>`. -/
  senderIn : Prop
  /-- `auto(std::forward<BulkSndr>(bulk_sndr))` is well-formed. -/
  decayWellFormed : Prop
  /-- `sender-for<BulkSndr, bulk_chunked_t>` or `sender-for<BulkSndr, bulk_unchunked_t>`. -/
  kind : BulkKind

/-- The result of `ts-domain::transform_sender(set_value_t, bulk_sndr, env)`
([exec.task.scheduler]/15): `not-a-sender()` if the completion scheduler of the
child's environment (queried through `FWD-ENV(env)`, defaulting to
`not-a-scheduler()`) is not a `task_scheduler`; otherwise a sender that, once
started, runs the bulk operation on that `task_scheduler`'s backend. -/
inductive TsTransformResult where
  /-- `not-a-sender()`. -/
  | notASender
  /-- A sender whose start connects `child` to a receiver `R` with environment
  `FWD-ENV(get_env(rcvr-copy))` and starts it. -/
  | bulkSender (kind : BulkKind) (shape : Nat) (fn : Nat → Nat × Nat)

/-- `sch` is a `task_scheduler` iff `call-with-default` found one on the
child's environment. -/
def tsDomainTransform (schIsTaskScheduler : Bool) (c : TsTransformConstraints BulkSndr EnvT)
    (shape : Nat) (fn : Nat → Nat × Nat) : TsTransformResult :=
  if schIsTaskScheduler then .bulkSender c.kind shape fn else .notASender

theorem tsDomainTransform_notASender (c : TsTransformConstraints BulkSndr EnvT) (shape : Nat)
    (fn : Nat → Nat × Nat) : tsDomainTransform false c shape fn = .notASender := by
  simp [tsDomainTransform]

theorem tsDomainTransform_bulkSender (c : TsTransformConstraints BulkSndr EnvT) (shape : Nat)
    (fn : Nat → Nat × Nat) :
    tsDomainTransform true c shape fn = .bulkSender c.kind shape fn := by
  simp [tsDomainTransform]

/-- `noexcept(is_nothrow_constructible_v<decay_t<BulkSndr>, BulkSndr>)`. -/
def tsTransformNoexcept (nothrowDecayCopy : Bool) : Bool := nothrowDecayCopy

/-- How the child sender completes once connected to `R` and started. -/
inductive ChildCompletion (V E : Type) where
  /-- The child completes with an error: forwarded unchanged to `rcvr`. -/
  | error (e : E)
  /-- The child completes with stopped: forwarded unchanged to `rcvr`. -/
  | stopped
  /-- The child completes with values `args` (decay-copied). -/
  | values (args : List V)
  deriving Repr

/-- The backend call made for a bulk operation of the given kind. -/
def backendCall (b : ParallelSchedulerBackend V) (kind : BulkKind) (shape : Nat)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    List (ProxyEffect V ExceptionPtr) :=
  match kind with
  | .chunked => b.scheduleBulkChunked shape r s
  | .unchunked => b.scheduleBulkUnchunked shape r s

theorem backendCall_chunked (b : ParallelSchedulerBackend V) (shape : Nat)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    backendCall b .chunked shape r s = b.scheduleBulkChunked shape r s := rfl

theorem backendCall_unchunked (b : ParallelSchedulerBackend V) (shape : Nat)
    (r : BulkItemReceiverProxy V ExceptionPtr) (s : PreallocatedStorage V ExceptionPtr) :
    backendCall b .unchunked shape r s = b.scheduleBulkUnchunked shape r s := rfl

/-- The backend call is determined by the bulk kind alone. -/
theorem backendCall_determined (b b' : ParallelSchedulerBackend V) (kind : BulkKind)
    (shape : Nat) (r : BulkItemReceiverProxy V ExceptionPtr)
    (s : PreallocatedStorage V ExceptionPtr)
    (h : b.scheduleBulkChunked = b'.scheduleBulkChunked)
    (h2 : b.scheduleBulkUnchunked = b'.scheduleBulkUnchunked) :
    backendCall b kind shape r s = backendCall b' kind shape r s := by
  cases kind <;> simp [backendCall, h, h2]

/-- Behavior when the transformed sender is connected to `rcvr` and started
([exec.task.scheduler]/15): error and stopped completions of `child` are
forwarded unchanged; a value completion leads to the backend's chunked or
unchunked bulk call with a bulk proxy for `rcvr` carrying `fn` and `args`. -/
def TsTransformResult.start (res : TsTransformResult) (b : ParallelSchedulerBackend V)
    (child : ChildCompletion V ExceptionPtr) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) : List (ProxyEffect V ExceptionPtr) :=
  match res with
  | .notASender => []
  | .bulkSender kind shape fn =>
    match child with
    | .values _args =>
      backendCall b kind shape (bulkProxyFor rcvr fun i _j => [.call (fn i).1 (fn i).2]) s
    | .error e => [.complete (.error e)]
    | .stopped => [.complete .stopped]

/-- Error completions of the child are forwarded unchanged. -/
theorem TsTransformResult.start_error (kind : BulkKind) (shape : Nat) (fn : Nat → Nat × Nat)
    (b : ParallelSchedulerBackend V) (e : ExceptionPtr)
    (rcvr : Receiver Rcvr V) (s : PreallocatedStorage V ExceptionPtr) :
    (TsTransformResult.bulkSender kind shape fn).start b (.error e) rcvr s =
      [.complete (.error e)] := by
  simp [TsTransformResult.start]

/-- Stopped completions of the child are forwarded unchanged. -/
theorem TsTransformResult.start_stopped (kind : BulkKind) (shape : Nat) (fn : Nat → Nat × Nat)
    (b : ParallelSchedulerBackend V) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) :
    (TsTransformResult.bulkSender kind shape fn).start b .stopped rcvr s =
      [.complete .stopped] := by
  simp [TsTransformResult.start]

/-- A value completion calls the backend's chunked override for a `bulk_chunked`
sender, with a proxy whose `execute(i, j)` calls the user's `fn`. -/
theorem TsTransformResult.start_values_chunked (shape : Nat) (fn : Nat → Nat × Nat)
    (b : ParallelSchedulerBackend V) (args : List V) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) :
    (TsTransformResult.bulkSender .chunked shape fn).start b (.values args) rcvr s =
      b.scheduleBulkChunked shape
        (bulkProxyFor rcvr fun i _j => [.call (fn i).1 (fn i).2]) s := by
  simp [TsTransformResult.start, backendCall]

/-- A value completion calls the backend's unchunked override for a
`bulk_unchunked` sender. -/
theorem TsTransformResult.start_values_unchunked (shape : Nat) (fn : Nat → Nat × Nat)
    (b : ParallelSchedulerBackend V) (args : List V) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) :
    (TsTransformResult.bulkSender .unchunked shape fn).start b (.values args) rcvr s =
      b.scheduleBulkUnchunked shape
        (bulkProxyFor rcvr fun i _j => [.call (fn i).1 (fn i).2]) s := by
  simp [TsTransformResult.start, backendCall]

/-- `not-a-sender()` performs nothing. -/
theorem TsTransformResult.start_notASender (b : ParallelSchedulerBackend V)
    (child : ChildCompletion V ExceptionPtr) (rcvr : Receiver Rcvr V)
    (s : PreallocatedStorage V ExceptionPtr) :
    TsTransformResult.notASender.start b child rcvr s = [] := by
  cases child <;> rfl

/-- The bulk proxy used for a value completion executes the user's callable
with the indices of the chunk: `r.execute(i, j)` is `f(i, j, args...)`. -/
theorem bulkProxyFor_executes_fn (rcvr : Receiver Rcvr V) (fn : Nat → Nat × Nat) (i _j : Nat) :
    (bulkProxyFor rcvr fun i _j => [.call (fn i).1 (fn i).2]).execute i j' =
      [.call (fn i).1 (fn i).2] := rfl

end CppStd.Exec.Part04
