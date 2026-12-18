import CppStd.Exec.Part02.ScheduleOn

/-!
# `then` / `upon_error` / `upon_stopped` and `let_value` / `let_error` / `let_stopped`

[exec.then] and [exec.let].
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## [exec.then] `execution::then`, `upon_error`, `upon_stopped` -/

/-- The three continuation adaptors of [exec.then]/1. -/
inductive ThenCpo where
  | then
  | uponError
  | uponStopped
  deriving Repr, DecidableEq, Inhabited

/-- `decayed-typeof<then-cpo>`. -/
def ThenCpo.tag : ThenCpo → Ty
  | .then => tagTy ids.thenCpo
  | .uponError => tagTy ids.uponError
  | .uponStopped => tagTy ids.uponStopped

/-- [exec.then]/4: `set-cpo` for `then`, `upon_error`, `upon_stopped`. -/
def ThenCpo.setTag : ThenCpo → CompletionTag
  | .then => .setValue
  | .uponError => .setError
  | .uponStopped => .setStopped

/-- [exec.then]/2: `then-cpo(sndr, f)` is ill-formed if `decltype((sndr))`
does not satisfy `sender` or `decltype((f))` does not satisfy
`movable-value`. -/
def thenWellFormed (ti : TypeInfo) (_c : ThenCpo) (sndr f : Ty) : Bool :=
  sender ti sndr && ti.movableValue f

/-- [exec.then]/3: otherwise `then-cpo(sndr, f)` is expression-equivalent to
`make-sender(then-cpo, f, sndr)`. -/
def thenExpr (c : ThenCpo) (f sndr : Ty) : Ty := makeSenderTy c.tag f [sndr]

/-- [exec.then]/4: `impls-for<then-cpo>::complete`: if `Tag` is `set-cpo`,
`TRY-SET-VALUE(rcvr, invoke(std::move(fn), args...))`; otherwise
`Tag()(std::move(rcvr), args...)`. `o` is the outcome of the invocation. -/
def thenComplete (c : ThenCpo) (tag : CompletionTag) (args : List Val) (o : Outcome Val) : Trace :=
  if tag == c.setTag then trySetValue o else [.completion tag args]

/-- [exec.then]/1, /5: the continuation is invoked on the `set-cpo`
completion and its result becomes the value completion. -/
theorem thenComplete_setCpo_returned (c : ThenCpo) (args : List Val) (v : Val) :
    thenComplete c c.setTag args (.returned v) = [.completion .setValue [v]] := by
  simp only [thenComplete, beq_self_eq_true, ite_true, trySetValue_returned]

theorem thenComplete_setCpo_threw (c : ThenCpo) (args : List Val) (e : Exn) :
    thenComplete c c.setTag args (.threw e) = [.completion .setError [.exn e]] := by
  simp only [thenComplete, beq_self_eq_true, ite_true, trySetValue_threw]

/-- [exec.then]/5: all other completion operations are forwarded unchanged. -/
theorem thenComplete_other (c : ThenCpo) {tag : CompletionTag} (h : tag ≠ c.setTag) (args : List Val)
    (o : Outcome Val) : thenComplete c tag args o = [.completion tag args] := by
  simp only [thenComplete, beq_iff_eq, h, ite_false]

/-- [exec.then]/4 `check-types<Sndr, Env...>`: for every `set-cpo(Ts...)`
signature of the child, `invocable<remove_cvref_t<data-type<Sndr>>, Ts...>`
shall hold; otherwise `unspecified-exception` is thrown. -/
def thenCheckTypes (ti : TypeInfo) (fuel : Nat) (c : ThenCpo) (Sndr : Ty) (envs : List Ty) : CheckResult :=
  match completionSignaturesOf ti fuel (ti.childType Sndr 0 |>.getD .void) envs with
  | none => .throwsUnspecified
  | some cs =>
    let fnTy := (ti.dataType Sndr).getD .void
    if (cs.filter (·.1 == c.setTag)).all (fun s => ti.invocable fnTy s.2) then .ok
    else .throwsUnspecified

theorem thenCheckTypes_ok (ti : TypeInfo) (fuel : Nat) (c : ThenCpo) (Sndr child fn : Ty) (envs : List Ty)
    (hc : ti.childType Sndr 0 = some child) (hf : ti.dataType Sndr = some fn)
    (hcs : completionSignaturesOf ti fuel child envs = some [])
    (_h : ti.invocable fn [] = true) : thenCheckTypes ti fuel c Sndr envs = .ok := by
  simp [thenCheckTypes, hcs, hc, hf]

theorem thenCheckTypes_notInvocable (ti : TypeInfo) (fuel : Nat) (c : ThenCpo) (Sndr child fn : Ty)
    (envs : List Ty) (hc : ti.childType Sndr 0 = some child) (hf : ti.dataType Sndr = some fn)
    (hcs : completionSignaturesOf ti fuel child envs = some [(c.setTag, [])])
    (h : ti.invocable fn [] = false) : thenCheckTypes ti fuel c Sndr envs = .throwsUnspecified := by
  simp [thenCheckTypes, hcs, hc, hf, h]

/-- [exec.then]/5: `then-cpo(sndr, f)` has undefined behavior unless the
returned sender invokes `f` (or a copy) with the child's result datums on the
`set-cpo` completion, uses the result as its value completion and forwards
all other completion operations unchanged. -/
def ThenOperationBehaviour (op : List Trace) (c : ThenCpo) : Prop :=
  ∀ t ∈ op,
    (∃ args v, Event.invoke args ∈ t ∧ Event.completion .setValue [v] ∈ t) ∨
    (∀ tag args, tag ≠ c.setTag → Event.completion tag args ∈ t)

/-- [exec.then]/5: the behavior class of `then-cpo(sndr, f)`. -/
def thenBehavior (ok : Bool) : BehaviorClass := if ok then .defined else .undefined

theorem thenBehavior_defined {ok : Bool} (h : ok = true) : thenBehavior ok = .defined := by
  simp [thenBehavior, h]

theorem thenBehavior_undefined {ok : Bool} (h : ok = false) : thenBehavior ok = .undefined := by
  simp [thenBehavior, h]

/-! ## [exec.let] `execution::let_value`, `let_error`, `let_stopped` -/

/-- The three `let` adaptors of [exec.let]/2. -/
inductive LetCpo where
  | letValue
  | letError
  | letStopped
  deriving Repr, DecidableEq, Inhabited

/-- `let-tag`, a unique empty class type for each `let-cpo`. -/
def LetCpo.tag : LetCpo → Ty
  | .letValue => tagTy ids.letValue
  | .letError => tagTy ids.letError
  | .letStopped => tagTy ids.letStopped

/-- [exec.let]/2: `set-cpo` for `let_value`, `let_error`, `let_stopped`. -/
def LetCpo.setTag : LetCpo → CompletionTag
  | .letValue => .setValue
  | .letError => .setError
  | .letStopped => .setStopped

/-- [exec.let]/2: `let-env(sndr, env)` is the first well-formed expression of
`SCHED-ENV(get_completion_scheduler<set-cpo>(get_env(sndr), FWD-ENV(env)))`,
`MAKE-ENV(get_domain, get_completion_domain<set-cpo>(...))`, and
`(void(sndr), env<>{})`. `completionSched` and `completionDom` are the
results of the two queries, `none` when ill-formed. -/
def letEnv (completionSched : Option Scheduler) (completionDom : Option Ty) : Env :=
  match completionSched with
  | some sch => schedEnv sch
  | none =>
    match completionDom with
    | some d => makeEnv .getDomain (.domain d)
    | none => emptyEnv

theorem letEnv_sched (sch : Scheduler) (completionDom : Option Ty) :
    letEnv (some sch) completionDom = schedEnv sch := rfl

theorem letEnv_domain (d : Ty) : letEnv none (some d) = makeEnv .getDomain (.domain d) := rfl

theorem letEnv_empty : letEnv none none = emptyEnv := rfl

/-- [exec.let]/3: `let-cpo(sndr, f)` is ill-formed if `sndr` is not a sender
or `f` is not a `movable-value`; `let_stopped(sndr, f)` is also ill-formed
if `F` does not satisfy `invocable`. -/
def letWellFormed (ti : TypeInfo) (c : LetCpo) (sndr f : Ty) : Bool :=
  sender ti sndr && ti.movableValue f && (! (c == .letStopped) || ti.invocable f [])

theorem letWellFormed_stopped_invocable (ti : TypeInfo) (sndr f : Ty)
    (h : letWellFormed ti .letStopped sndr f = true) : ti.invocable f [] = true := by
  simp only [letWellFormed, Bool.and_eq_true] at h
  have h2 := h.2
  simpa using h2

theorem letWellFormed_stopped_notInvocable (ti : TypeInfo) (sndr f : Ty)
    (h : ti.invocable f [] = false) : letWellFormed ti .letStopped sndr f = false := by
  simp [letWellFormed, h]

theorem letWellFormed_other (ti : TypeInfo) (sndr f : Ty) (hs : sender ti sndr) (hm : ti.movableValue f)
    (c : LetCpo) (hc : c != .letStopped) : letWellFormed ti c sndr f = true := by
  simp only [bne_iff_ne] at hc
  simp [letWellFormed, hs, hm, hc]

/-- [exec.let]/4: otherwise `let-cpo(sndr, f)` is expression-equivalent to
`make-sender(let-cpo, f, sndr)`. -/
def letExpr (c : LetCpo) (f sndr : Ty) : Ty := makeSenderTy c.tag f [sndr]

/-- [exec.let]/6: `let-data<Sndr, Fn>` holds the child sender and the
callable. -/
def letDataTy (child fn : Ty) : Ty := .tpl ids.letData (.ofList [child, fn])

/-- [exec.let]/6: `let-cpo.transform_sender(s, es...)` is
`make-sender(let-tag{}, let-data{s.template get<2>(), s.template get<1>()})`
with `s` evaluated once. -/
def letTransform (c : LetCpo) (child fn : Ty) : Ty :=
  makeSenderTy c.tag (letDataTy child fn) []

theorem letTransform_shape (c : LetCpo) (child fn : Ty) :
    letTransform c child fn = .productType c.tag (letDataTy child fn) .nil := rfl

/-- [exec.let]/8: the environment of `receiver2<Rcvr, Env>` answers a query
with `env.query(q, args...)` when valid; otherwise, for a forwarding query,
with `get_env(rcvr).query(q, args...)`; otherwise it is ill-formed. -/
def receiver2Env (env rcvrEnv : Env) : Env := joinEnv env (fwdEnv rcvrEnv)

theorem receiver2Env_env (env rcvrEnv : Env) (q : Query) (v : QueryVal)
    (h : env.query q = some v) : (receiver2Env env rcvrEnv).query q = some v :=
  joinEnv_left env (fwdEnv rcvrEnv) q v h

theorem receiver2Env_rcvr (env rcvrEnv : Env) (q : Query) (v : QueryVal)
    (h : env.query q = none) (hf : forwardingQuery q) (hr : rcvrEnv.query q = some v) :
    (receiver2Env env rcvrEnv).query q = some v :=
  joinEnv_right env (fwdEnv rcvrEnv) q v h (by rw [fwdEnv_forwards rcvrEnv q hf]; exact hr)

theorem receiver2Env_illFormed (env rcvrEnv : Env) (q : Query)
    (h : env.query q = none) (hf : ¬ forwardingQuery q) :
    (receiver2Env env rcvrEnv).query q = none :=
  joinEnv_none env (fwdEnv rcvrEnv) q h (fwdEnv_hides rcvrEnv q hf)

/-- The type of the exposition-only `receiver` of `let-state`. -/
def letReceiverTy : Ty := tagTy ids.letReceiver

/-- The type of `receiver2<Rcvr, Env>`. -/
def receiver2Ty (rcvrTy envTy : Ty) : Ty := .tpl ids.receiver2 (.ofList [rcvrTy, envTy])

/-- [exec.let]/9: `is-valid-let-sender<Ts>` is true iff the decayed datums
are constructible from the datums, `Fn` is invocable with them, the result
is a sender and, given environments, a `sender_in` them. `envTys` is the
pack `env-t` of the joined environments (empty when there are none). -/
def isValidLetSender (ti : TypeInfo) (fuel : Nat) (Fn : Ty) (Ts : List Ty) (envTys : List Ty) : Bool :=
  Ts.all (fun t => ti.constructibleFrom t.decay [t]) &&
  ti.invocable Fn (Ts.map Ty.decay) &&
  (ti.invokeResult Fn (Ts.map Ty.decay)).all (fun S => sender ti S &&
    (envTys.isEmpty || senderIn ti fuel S envTys))

/-- The `set-cpo(Ts...)` signatures of the child in the environment. -/
def letSigs (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr : Ty) (envs : List Ty) : List Sig :=
  ((completionSignaturesOf ti fuel (ti.childType Sndr 0 |>.getD .void) envs).getD []).filter (·.1 == c.setTag)

/-- [exec.let]/9 `check-types<Sndr, Env...>`: for every `set-cpo(Ts...)`
signature, `is-valid-let-sender<Ts>` shall hold; otherwise
`unspecified-exception` is thrown. `envTys` is the `env-t` pack. -/
def letCheckTypes (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr : Ty) (envs envTys : List Ty) :
    CheckResult :=
  match completionSignaturesOf ti fuel (ti.childType Sndr 0 |>.getD .void) envs with
  | none => .throwsUnspecified
  | some _ =>
    let Fn := (ti.dataType Sndr).getD .void
    if (letSigs ti fuel c Sndr envs).all (fun s => isValidLetSender ti fuel Fn s.2 envTys) then .ok
    else .throwsUnspecified

theorem letCheckTypes_ok (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr child fn : Ty) (envs envTys : List Ty)
    (hc : ti.childType Sndr 0 = some child) (hf : ti.dataType Sndr = some fn)
    (hcs : completionSignaturesOf ti fuel child envs = some [])
    (_h : isValidLetSender ti fuel fn [] envTys = true) :
    letCheckTypes ti fuel c Sndr envs envTys = .ok := by
  simp [letCheckTypes, hcs, hc, hf, letSigs]

/-- [exec.let]/10: the state of a `let` operation: the callable, the
environment of the inner receiver, the stored arguments (`args`) and the
nested operation state (`ops`). -/
structure LetState where
  /-- `env`, of type `env_t`. -/
  env : Env
  /-- `args`: an object of `args_variant_t`. -/
  args : ContinuesOnResult
  /-- `ops`: an object of `ops_variant_t`: no operation, the child's, or
  the operation state of the sender returned by `f`. -/
  ops : Option (Option Ty)
  deriving Inhabited

/-- [exec.let]/10 `impl`: on a `set-cpo` completion, the datums are stored,
`f` is applied to them, the resulting sender is connected to `receiver2`
and started; on an exception, `set_error(rcvr, current_exception())` unless
that cannot throw. Other completions are forwarded. -/
def letImpl (c : LetCpo) (tag : CompletionTag) (args : List Val) (o : Outcome Ty)
    (nothrow : Bool) (st : LetState) : LetState × Trace :=
  if tag == c.setTag then
    match o with
    | .returned sndr => ({ st with args := .result tag args, ops := some (some sndr) }, [])
    | .threw e =>
      ({ st with ops := some none }, if nothrow then [] else [.completion .setError [.exn e]])
  else (st, [.completion tag args])

theorem letImpl_other (c : LetCpo) {tag : CompletionTag} (h : tag ≠ c.setTag) (args : List Val)
    (o : Outcome Ty) (nothrow : Bool) (st : LetState) :
    letImpl c tag args o nothrow st = (st, [.completion tag args]) := by
  simp [letImpl, h]

theorem letImpl_setCpo_returned (c : LetCpo) (args : List Val) (sndr : Ty) (nothrow : Bool)
    (st : LetState) :
    letImpl c c.setTag args (.returned sndr) nothrow st =
      ({ st with args := .result c.setTag args, ops := some (some sndr) }, []) := by
  simp [letImpl]

/-- When applying `f` throws and the sequence is potentially throwing, the
error is forwarded to the outer receiver and no nested operation is started. -/
theorem letImpl_setCpo_threw_throwing {nothrow : Bool} (h : nothrow = false) (c : LetCpo) (args : List Val)
    (e : Exn) (st : LetState) :
    letImpl c c.setTag args (.threw e) nothrow st =
      ({ st with ops := some none }, [.completion .setError [.exn e]]) := by
  simp [letImpl, h]

/-- [exec.let]/14: `args_variant_t` is `variant<monostate, as-tuple<LetSigs>...>`
with duplicate types removed, where `as-tuple<Tag(Args...)>` is
`decayed-tuple<Args...>`. -/
def letArgsAlternatives (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr : Ty) (envs : List Ty) : List Ty :=
  ((.monostate :: (letSigs ti fuel c Sndr envs).map (fun s => decayedTuple s.2))).eraseDups

def letArgsVariant (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr : Ty) (envs : List Ty) : Ty :=
  .variant (.ofList (letArgsAlternatives ti fuel c Sndr envs))

theorem letArgsVariant_mem_monostate (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr : Ty) (envs : List Ty) :
    Ty.monostate ∈ letArgsAlternatives ti fuel c Sndr envs := by
  simp only [letArgsAlternatives, List.mem_eraseDups]
  simp

/-- [exec.let]/15: `as-sndr2<Tag(Args...)>` is
`call-result-t<F, decay_t<Args>&...>`. -/
def asSndr2 (ti : TypeInfo) (Fn : Ty) (s : Sig) : Ty :=
  (ti.invokeResult Fn (s.2.map Ty.decay)).getD .void

/-- [exec.let]/15: `ops_variant_t` is `variant<monostate,
connect_result_t<child_t, receiver>, connect_result_t<as-sndr2<LetSigs>,
receiver2<Rcvr, env_t>>...>` with duplicates removed. -/
def letOpsVariant (ti : TypeInfo) (fuel : Nat) (c : LetCpo) (Sndr child fn rcvrTy envTy : Ty)
    (envs : List Ty) : Ty :=
  let childOp := (ti.connectResult child letReceiverTy).getD .void
  let innerOp := fun s : Sig =>
    (ti.connectResult (asSndr2 ti fn s) (receiver2Ty rcvrTy envTy)).getD .void
  .variant (.ofList (((.monostate :: childOp :: (letSigs ti fuel c Sndr envs).map innerOp)).eraseDups))

/-- [exec.let]/16: the `requires-clause` of the `get-state` lambda is
satisfied iff `args_variant_t` and `ops_variant_t` are well-formed. -/
def letGetStateRequires (argsVariantWF opsVariantWF : Bool) : Bool := argsVariantWF && opsVariantWF

theorem letGetStateRequires_iff (a b : Bool) :
    letGetStateRequires a b = true ↔ a = true ∧ b = true := by
  simp [letGetStateRequires]

/-- [exec.let]/17: `start` starts `get<op_t>(state.ops)`: the child's
operation state. `none` when there is none to start. -/
def letStart (st : LetState) : Option Ty :=
  match st.ops with
  | some (some op) => some op
  | _ => none

theorem letStart_childRunning (st : LetState) : letStart st = st.ops.bind id := by
  cases st with
  | mk _ _ ops =>
    cases ops with
    | none => rfl
    | some o => cases o with
      | none => rfl
      | some op => rfl

/-- [exec.let]/18: `connect(out_sndr, rcvr)` has undefined behavior unless
the operation invokes `f` when `set-cpo` is called with `sndr`'s result
datums, makes its completion depend on the completion of the sender returned
by `f`, and propagates the other completion operations sent by `sndr`. -/
def LetOperationBehaviour (op : List Trace) (c : LetCpo) : Prop :=
  ∀ t ∈ op,
    (∃ args, Event.invoke args ∈ t) ∨
    (∀ tag args, tag ≠ c.setTag → Event.completion tag args ∈ t)

/-- [exec.let]/18: the behavior class of `connect(out_sndr, rcvr)`. -/
def letBehavior (ok : Bool) : BehaviorClass := if ok then .defined else .undefined

theorem letBehavior_defined {ok : Bool} (h : ok = true) : letBehavior ok = .defined := by
  simp [letBehavior, h]

theorem letBehavior_undefined {ok : Bool} (h : ok = false) : letBehavior ok = .undefined := by
  simp [letBehavior, h]

end CppStd.Exec.Part02
