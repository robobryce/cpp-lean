import CppStd.Exec.Part04.AsAwaitable

/-!
# [exec.affine] `execution::affine` and [exec.inline.scheduler] `execution::inline_scheduler`
-/

namespace CppStd.Exec.Part04

/-! ## [exec.affine] -/

/-- `affine` ([exec.affine]/1) adapts a sender into one that completes on the
receiver's scheduler. `affine(sndr)` ([exec.affine]/2): ill-formed if `decltype((sndr))` does
not satisfy `sender`; otherwise `make-sender(affine, env<>(), sndr)`: a
sender with tag `affine_t`, an empty environment and the child `sndr`. -/
structure AffineSender (Sndr R : Type) where
  /-- The adapted sender `sndr`. -/
  child : Sndr
  /-- `env<>()`: no data. -/
  env : Env R := Env.empty
  deriving Repr

/-- Conformance of the expression `affine(sndr)`. -/
def affineWellFormed (isSender : Bool) : Conformance :=
  if isSender then .wellFormed else .illFormed

theorem affineWellFormed_iff (isSender : Bool) :
    affineWellFormed isSender = .wellFormed ↔ isSender = true := by
  simp [affineWellFormed]

/-- `affine(sndr)` for a sender is `make-sender(affine, env<>(), sndr)`. -/
def affine (isSender : Bool) (sndr : Sndr) : AffineSender Sndr R :=
  if isSender then ⟨sndr, Env.empty⟩ else ⟨sndr, Env.empty⟩

/-- `UNSTOPPABLE-SCHEDULER(sch)` ([exec.affine]/3): an expression `e` whose
type models `scheduler`, such that (1) `schedule(e)` is expression-equivalent
to `unstoppable(schedule(sch))`, (2) `e.query(q, args...)` is expression-equivalent
to `sch.query(q, args...)`, and (3) `e == UNSTOPPABLE-SCHEDULER(other)` is
expression-equivalent to `sch == other`. -/
structure UnstoppableScheduler (R : Type) [DecidableEq R] where
  /-- `sch`, modeling `scheduler`. -/
  sch : Scheduler R
  /-- `e`: the adapted scheduler. -/
  e : Scheduler R
  /-- `unstoppable(schedule(sch))`: the sender `schedule(e)` is equivalent to. -/
  scheduleUnstoppable : Prop
  /-- Condition (2). -/
  query_eq : ∀ q, e.env.query q = sch.env.query q
  /-- Condition (3). -/
  eq_eq : ∀ (other : Scheduler R), (e.resource = other.resource) = (sch.resource = other.resource)

/-- Condition (1) is a property of the two schedule expressions; this record
ties it to the only observable the model keeps: both schedulers name the same
resource. -/
theorem UnstoppableScheduler.same_resource [DecidableEq R] (u : UnstoppableScheduler R) :
    u.e.resource = u.sch.resource := by
  have := u.eq_eq u.e
  simp at this
  exact this.symm

/-- The queries of an unstoppable scheduler are those of the underlying
scheduler. -/
theorem UnstoppableScheduler.query [DecidableEq R] (u : UnstoppableScheduler R) (q : Query) :
    u.e.env.query q = u.sch.env.query q := u.query_eq q

instance [DecidableEq R] : BEq (Scheduler R) := inferInstanceAs (BEq (Scheduler R))

/-! ### `affine.transform_sender(sndr, ev)` ([exec.affine]/4) -/

/-- The result of `affine.transform_sender(sndr, ev)`: ill-formed if
`sender-for<Sndr, affine_t>` is `false`; otherwise the child's `affine()` member
if that is well-formed, else `continues_on(child, UNSTOPPABLE-SCHEDULER(get_start_scheduler(ev)))`. -/
inductive AffineTransform (Sndr R : Type) [DecidableEq R] where
  /-- `sender-for<Sndr, affine_t>` is `false`. -/
  | illFormed
  /-- `std::forward_like<Sndr>(child).affine()`. -/
  | childAffine (child : Sndr)
  /-- `continues_on(std::forward_like<Sndr>(child), UNSTOPPABLE-SCHEDULER(get_start_scheduler(ev)))`. -/
  | continuesOn (child : Sndr) (u : UnstoppableScheduler R)

/-- The transformation: `auto& [_, _, child] = sndr;` then the `if constexpr`. -/
def affineTransform [DecidableEq R] (senderFor hasAffineMember : Bool) (child : Sndr)
    (unstoppableOf : Scheduler R → UnstoppableScheduler R) (ev : Env (Scheduler R)) :
    AffineTransform Sndr R :=
  if senderFor then
    if hasAffineMember then .childAffine child
    else
      match ev.query Query.getStartScheduler with
      | some sch => .continuesOn child (unstoppableOf sch)
      | none => .illFormed
  else .illFormed

/-- With an `affine()` member on the child, `transform_sender` returns
`child.affine()` and is never ill-formed when `sender-for` holds. -/
def AffineTransform.isIllFormed [DecidableEq R] : AffineTransform Sndr R → Bool
  | .illFormed => true
  | _ => false

theorem affineTransform_childAffine [DecidableEq R] (child : Sndr)
    (unstoppableOf : Scheduler R → UnstoppableScheduler R) (ev : Env (Scheduler R)) :
    affineTransform true true child unstoppableOf ev = .childAffine child := by
  simp [affineTransform]

/-- Without the member, the child continues on the unstoppable scheduler of the
environment's start scheduler. -/
theorem affineTransform_continuesOn [DecidableEq R] (child : Sndr)
    (unstoppableOf : Scheduler R → UnstoppableScheduler R) (ev : Env (Scheduler R))
    (sch : Scheduler R) (h : ev.query Query.getStartScheduler = some sch) :
    affineTransform true false child unstoppableOf ev =
      .continuesOn child (unstoppableOf sch) := by
  simp [affineTransform, h]

/-- `sender-for<Sndr, affine_t>` `false` makes `transform_sender` ill-formed. -/
theorem affineTransform_illFormed_of_not_senderFor [DecidableEq R] (child : Sndr)
    (unstoppableOf : Scheduler R → UnstoppableScheduler R) (ev : Env (Scheduler R))
    (_h : senderFor = false) :
    affineTransform false hasAffineMember child unstoppableOf ev = .illFormed := by
  simp [affineTransform, _h]

/-- With `sender-for` true, the result is never ill-formed when the environment
has a start scheduler. -/
theorem affineTransform_not_illFormed [DecidableEq R] (child : Sndr)
    (unstoppableOf : Scheduler R → UnstoppableScheduler R) (ev : Env (Scheduler R))
    (sch : Scheduler R) (h : ev.query Query.getStartScheduler = some sch) :
    (affineTransform true hasAffineMember child unstoppableOf ev).isIllFormed = false := by
  rw [affineTransform]
  cases hasAffineMember <;> simp [h, AffineTransform.isIllFormed]

/-! ### `get_completion_signatures` ([exec.affine]/6) and `start` ([exec.affine]/7) -/

/-- `get_completion_signatures<OutSndr, Env>()` exits with an exception if
`get_start_scheduler(get_env(out_rcvr))` is ill-formed or does not satisfy
`infallible-scheduler<Env>`; otherwise it yields the signatures. -/
def affineCompletionSignatures (sigs : CompletionSignatures V E)
    (startSchedulerOk : Bool) : Except ExceptionPtr (CompletionSignatures V E) :=
  if startSchedulerOk then .ok sigs else .error ⟨0⟩

theorem affineCompletionSignatures_throws (sigs : CompletionSignatures V E) :
    affineCompletionSignatures sigs false = .error ⟨0⟩ := by
  simp [affineCompletionSignatures]

theorem affineCompletionSignatures_ok (sigs : CompletionSignatures V E) :
    affineCompletionSignatures sigs true = .ok sigs := by
  simp [affineCompletionSignatures]

/-- The execution agents `start(op)` involves ([exec.affine]/7). -/
inductive AffineAgent where
  /-- The execution agent calling `start(op)`. -/
  | current
  /-- An execution agent of the execution resource of `sch`. -/
  | resource (r : Nat)
  deriving Repr, DecidableEq

/-- Events of `start(op)` for an operation state connecting `affine(sndr)` to
`out_rcvr`, each on some execution agent. -/
inductive AffineEvent where
  /-- `start(op)` returns. -/
  | startReturns
  /-- The completion operation is called on `out_rcvr`. -/
  | complete
  deriving Repr, DecidableEq

/-- A run of `start(op)`: a sequence of `(agent, event)` pairs. -/
abbrev AffineTrace := List (AffineAgent × AffineEvent)

/-- Whether a completion operation precedes the return of `start(op)`. -/
def completesBeforeStart (t : AffineTrace) : Bool :=
  (t.takeWhile fun e => e.2 != .startReturns).any fun e => e.2 == .complete

/-- Behavior of `start(op)` for an operation state connecting `affine(sndr)`
to `out_rcvr` with environment `Env` ([exec.affine]/7): `sndr` is started on
the current execution agent; the completion operation on `out_rcvr` is executed
on an execution agent of the execution resource associated with `sch`; and a
completion before `start(op)` returns is permitted only when the current
execution resource is `sch`'s resource. -/
structure AffineStartSpec (R : Type) where
  /-- `get_start_scheduler(get_env(out_rcvr))`, if well-formed. -/
  sch : Scheduler R
  /-- Every completion in the trace runs on `sch`'s resource. -/
  completes_on_resource : ∀ t : AffineTrace, ∀ a ∈ t, a.2 = .complete →
    a.1 = .resource sch.resource
  /-- A completion before `start` returns is permitted only if the current
  resource is `sch`'s resource. -/
  early_completion_only_on_same_resource : ∀ t : AffineTrace, completesBeforeStart t = true →
    ∀ (currentResource : Nat), currentResource ≠ sch.resource → False

/-- From the spec: on a different current resource no completion precedes the
return of `start(op)`. -/
theorem AffineStartSpec.no_early_completion {R : Type} (spec : AffineStartSpec R)
    (t : AffineTrace) (currentResource : Nat) (h : currentResource ≠ spec.sch.resource) :
    completesBeforeStart t = false := by
  cases hb : completesBeforeStart t with
  | false => rfl
  | true => exact (spec.early_completion_only_on_same_resource t hb currentResource h).elim

/-- A trace that only completes after `start` returns satisfies the early
completion condition regardless of resources. -/
theorem completesBeforeStart_cons_start (a : AffineAgent) (t : AffineTrace) :
    completesBeforeStart ((a, .startReturns) :: t) = false := by
  simp [completesBeforeStart]

theorem completesBeforeStart_cons_complete (a : AffineAgent) (t : AffineTrace) :
    completesBeforeStart ((a, .complete) :: t) = true := by
  simp [completesBeforeStart]

/-- Implementations should provide `affine` member functions for senders
known to resume on their start scheduler ([exec.affine]/5, recommended): the
listed senders. -/
def recommendedAffineMembers : List String :=
  ["just", "just_error", "just_stopped", "read_env", "write_env"]

/-! ## [exec.inline.scheduler] -/

/-- `execution::inline_scheduler` ([exec.inline.scheduler]/1): a stateless
class modeling `scheduler`; all objects are equal. -/
abbrev InlineScheduler := Unit

/-- All objects of type `inline_scheduler` are equal
([exec.inline.scheduler]/1, `operator==` defaulted). -/
theorem inlineScheduler_all_equal (a b : InlineScheduler) : a = b := by
  cases a; cases b; rfl

/-- `sch.query(q, args...)` is expression-equivalent to
`inline-attrs<set_value_t()>().query(q, args...)`: `inline-attrs` is an
exposition-only queryable of [exec.sched]. -/
def inlineSchedulerQuery (inlineAttrs : Env R) [DecidableEq R] (_sch : InlineScheduler)
    (q : Query) : Option R :=
  inlineAttrs.query q

/-- `inline-sender` ([exec.inline.scheduler]/2): exposition-only type
satisfying `sender`; its completion signatures are
`completion_signatures<set_value_t()>`. -/
structure InlineSender where
  deriving Repr

/-- `completion_signatures_of_t<inline-sender>` is `completion_signatures<set_value_t()>`. -/
def InlineSender.signatures (V E : Type) : CompletionSignatures V E := setValueSig V E

/-- `inline-state<Rcvr>` ([exec.inline.scheduler]/3-4): holds a copy of the
receiver it was connected to; `start(o)` ([exec.inline.scheduler]/4) invokes
`start(op)` with an inline-state object. -/
structure InlineState (Rcvr : Type) where
  /-- `REC(o)`: the receiver, initialized with `rcvr` passed to `connect`. -/
  rcvr : Rcvr
  deriving Repr

/-- `connect(sndr, rcvr)` has type `inline-state<remove_cvref_t<decltype((rcvr))>>`
and is potentially-throwing if and only if `((void)sndr, auto(rcvr))` is. -/
def inlineConnectThrows (rcvrCopyThrows : Bool) : Bool := rcvrCopyThrows

/-- `start(o)` is equivalent to `set_value(std::move(REC(o)))`: the sender
completes with `set_value_t()` on the stored receiver. -/
def InlineState.start [Inhabited Rcvr] (_o : InlineState Rcvr) : Completion V E :=
  .value none

/-- `start(o)` performs exactly a value completion without datums on
`REC(o)`. -/
theorem InlineState.start_eq_setValue [Inhabited Rcvr] (o : InlineState Rcvr) :
    o.start = Completion.value (V := V) (E := E) none := rfl

/-- `inline-sender` completes successfully (`set_value`), so when connected to
`rcvr` and started, `rcvr` receives `set_value`. -/
theorem inlineSender_completes_with_value [Inhabited Rcvr] (_s : InlineSender)
    (rcvr : Rcvr) : ((InlineState.mk rcvr).start (V := V) (E := E)).sig ∈ setValueSig V E := by
  simp [InlineState.start, Completion.sig, setValueSig]

end CppStd.Exec.Part04
