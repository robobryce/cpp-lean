import CppStd.Exec.Part02.AdaptGeneral

/-!
# The inner receiver of `let_value`, `let_error` and `let_stopped`

[exec.let]/10 defines the exposition-only class templates `receiver2<Rcvr, Env>`
and `let-state`, whose member functions forward completions to the outer
receiver and whose `impl` member connects the sender returned by the callable
to a `receiver2` holding a reference to the outer receiver and the state's
`env`. This file gives those classes as data with their member functions, and
derives the exception specification of the nested `connect` from the three
facts the draft conjoins.
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## `receiver2<Rcvr, Env>` ([exec.let]/10) -/

/-- [exec.let]/10: `receiver2<Rcvr, Env>` holds a reference to the outer
receiver `rcvr` and a copy of the state's `env`. -/
structure LetReceiver2 where
  /-- `Rcvr& rcvr`. -/
  rcvr : Nat
  /-- `Env env`: the let-env of the child. -/
  env : Env
  deriving Inhabited

/-- [exec.let]/10: the `set_value`, `set_error` and `set_stopped` member
functions of `receiver2` are `noexcept` and forward the completion to the
outer receiver unchanged. -/
def letReceiver2Complete (_r : LetReceiver2) (tag : CompletionTag) (args : List Val) : Trace :=
  [.completion tag args]

/-- Forwarding preserves the tag and the datums, and emits exactly one
completion, on the outer receiver. -/
theorem letReceiver2Complete_iff (_r : LetReceiver2) (tag : CompletionTag) (args : List Val)
    (t : Trace) : letReceiver2Complete r tag args = t ↔ t = [.completion tag args] := by
  simp only [letReceiver2Complete, eq_comm]

/-- The completion is observed by the outer receiver `rcvr` and by nobody
else: `receiver2` has no receiver of its own. -/
theorem letReceiver2Complete_single (_r : LetReceiver2) (tag : CompletionTag) (args : List Val) :
    (letReceiver2Complete r tag args).length = 1 := rfl

/-- [exec.let]/10: `get_env()` of `receiver2` returns an environment that
answers a query with `env`'s answer if that is valid and otherwise, for a
forwarding query, with the outer receiver's answer; any other query is
ill-formed (`none`). -/
def letReceiver2GetEnv (r : LetReceiver2) (rcvrEnv : Env) (q : Query) : Option QueryVal :=
  match r.env.query q with
  | some v => some v
  | none => if forwardingQuery q then rcvrEnv.query q else none

/-- The environment of `receiver2` agrees with the let-env on every query the
let-env answers. -/
theorem letReceiver2GetEnv_of_env (r : LetReceiver2) (rcvrEnv : Env) (q : Query)
    (h : (r.env.query q).isSome = true) : letReceiver2GetEnv r rcvrEnv q = r.env.query q := by
  simp only [letReceiver2GetEnv]
  split
  · rename_i _ heq; exact heq.symm
  · rename_i hnone
    rw [hnone] at h
    cases h

/-- For a forwarding query the let-env does not answer, the environment of
`receiver2` falls back to the outer receiver's environment. -/
theorem letReceiver2GetEnv_forward (r : LetReceiver2) (rcvrEnv : Env) (q : Query)
    (h : r.env.query q = none) (hf : forwardingQuery q) :
    letReceiver2GetEnv r rcvrEnv q = rcvrEnv.query q := by
  simp only [letReceiver2GetEnv, h, hf, ite_true]

/-- A non-forwarding query the let-env does not answer is ill-formed on
`receiver2`'s environment. -/
theorem letReceiver2GetEnv_illFormed (r : LetReceiver2) (rcvrEnv : Env) (q : Query)
    (h : r.env.query q = none) (hf : forwardingQuery q = false) :
    letReceiver2GetEnv r rcvrEnv q = none := by
  simp only [letReceiver2GetEnv, h, hf]
  rfl

/-! ## `let-state` and its `impl` member ([exec.let]/10) -/

/-- [exec.let]/10: `let-state<Cpo, Sndr, Fn, Rcvr, ArgsVariant, OpsVariant>`
holds the callable, the let-env, the stored arguments and the nested
operation states. -/
structure LetStateClass where
  /-- `Fn fn`. -/
  fn : Ty
  /-- `env_t env`. -/
  env : Env
  /-- `ArgsVariant args`. -/
  args : List Val
  /-- `OpsVariant ops`: `none` is `monostate`. -/
  ops : Option Ty
  deriving Inhabited

/-- [exec.let]/10 `impl`: on the let completion tag the datums are stored
(`args.emplace<args_t>`), the nested operation state is reset to `monostate`,
the callable is applied, the resulting sender is connected to
`receiver2{rcvr, env}` and the operation is started; if that throws and the
sequence is not `nothrow`, `set_error(rcvr, current_exception())` is emitted.
Other completions are forwarded. This is the class's view of `letImpl`. -/
def letStateImpl (c : LetCpo) (st : LetStateClass) (_rcvr : Nat) (tag : CompletionTag)
    (args : List Val) (o : Outcome Ty) (nothrow : Bool) : LetStateClass × Trace :=
  if tag == c.setTag then
    match o with
    | .returned sndr => ({ st with ops := some sndr }, [])
    | .threw e =>
      ({ st with ops := none }, if nothrow then [] else [.completion .setError [.exn e]])
  else (st, [.completion tag args])

/-- The class's `impl` agrees with the operation-level `letImpl` on the
trace it emits, on every outcome. -/
theorem letStateImpl_eq_letImpl (c : LetCpo) (fn : Ty) (env : Env) (args : List Val)
    (ops : Option (Option Ty)) (rcvr : Nat) (tag : CompletionTag) (o : Outcome Ty) (nothrow : Bool)
    (fargs : List Val) :
    (letStateImpl c { fn := fn, env := env, args := args, ops := ops.bind id } rcvr tag fargs o nothrow).2 =
      (letImpl c tag fargs o nothrow { env := env, args := .result tag fargs, ops := ops }).2 := by
  simp only [letStateImpl]
  split
  · rename_i hb
    simp only [letImpl]
    rw [hb]
    cases o <;> simp
  · rename_i hb
    simp only [letImpl, Bool.eq_false_iff.mpr hb]
    simp

/-- Completions other than the let completion tag are forwarded unchanged. -/
theorem letStateImpl_other (c : LetCpo) (st : LetStateClass) (rcvr : Nat) (args : List Val) {tag : CompletionTag}
    (h : tag ≠ c.setTag) (o : Outcome Ty) (nothrow : Bool) :
    letStateImpl c st rcvr tag args o nothrow = (st, [.completion tag args]) := by
  simp only [letStateImpl, Bool.eq_false_iff.mpr (fun hb => h (beq_iff_eq.mp hb))]
  simp

/-! ## The exception specification of the nested `connect` -/

/-- Facts owned by other subclauses: `is_nothrow_constructible_v<T, Args...>`,
`is_nothrow_applicable_v<F, Args...>` ([meta.unary.prop]) and
`noexcept(connect(sndr, rcvr))` ([expr.unary.noexcept]). -/
structure LetNoexceptFacts where
  /-- `is_nothrow_constructible_v<T, Args...>`. -/
  nothrowConstructible : Ty → List Ty → Bool
  /-- `is_nothrow_applicable_v<F, Args...>`. -/
  nothrowApplicable : Ty → List Ty → Bool
  /-- `noexcept(connect(sndr, rcvr))`. -/
  connectNoexcept : Ty → Ty → Bool

/-- [exec.let]/10: in the `catch` handler, `nothrow` is the conjunction of
three facts: the stored arguments are nothrow-constructible, the callable is
nothrow-applicable to them, and the nested `connect` does not throw. -/
def letNothrow (nf : LetNoexceptFacts) (fn argsTy sndr receiverTy : Ty) (datums : List Ty) : Bool :=
  nf.nothrowConstructible argsTy datums && nf.nothrowApplicable fn [argsTy] &&
    nf.connectNoexcept sndr receiverTy

/-- [exec.let]/10: the `receiver2` the nested sender is connected to holds
the outer receiver and the let-env. -/
def letReceiver2Ty (rcvrTy envTy : Ty) : Ty :=
  .tpl ids.letReceiver (.ofList [rcvrTy, envTy])

/-- If any of the three facts fails, the nested operation is potentially
throwing: `nothrow` is `false`. -/
theorem letNothrow_eq_false {nf : LetNoexceptFacts} {fn argsTy sndr receiverTy : Ty} {datums : List Ty}
    (h : nf.nothrowConstructible argsTy datums = false ∨
      nf.nothrowApplicable fn [argsTy] = false ∨ nf.connectNoexcept sndr receiverTy = false) :
    letNothrow nf fn argsTy sndr receiverTy datums = false := by
  rcases h with h | h | h
  · simp [letNothrow, h]
  · simp [letNothrow, h]
  · simp [letNothrow, h]

/-- If all three facts hold, `nothrow` is `true`: an exception escaping the
nested connect is swallowed and `set_error` is not emitted. -/
theorem letNothrow_eq_true {nf : LetNoexceptFacts} {fn argsTy sndr receiverTy : Ty} {datums : List Ty}
    (h1 : nf.nothrowConstructible argsTy datums = true)
    (h2 : nf.nothrowApplicable fn [argsTy] = true)
    (h3 : nf.connectNoexcept sndr receiverTy = true) :
    letNothrow nf fn argsTy sndr receiverTy datums = true := by
  simp [letNothrow, h1, h2, h3]

/-- With `nothrow` derived from the three facts, `impl` emits no completion
when the callable's application throws. -/
theorem letImpl_threw_nothrow_derived (c : LetCpo) (nf : LetNoexceptFacts) (fn argsTy sndr receiverTy : Ty)
    (datumsTys : List Ty) (datums : List Val) (e : Exn) (st : LetState)
    (h1 : nf.nothrowConstructible argsTy datumsTys = true)
    (h2 : nf.nothrowApplicable fn [argsTy] = true)
    (h3 : nf.connectNoexcept sndr receiverTy = true) :
    letImpl c c.setTag datums (.threw e)
        (letNothrow nf fn argsTy sndr receiverTy datumsTys) st =
      ({ st with ops := some none }, []) := by
  rw [letNothrow_eq_true h1 h2 h3]
  simp [letImpl]

/-- If the nested `connect` may throw, `impl` emits `set_error(rcvr,
current_exception())` when the callable's application throws. -/
theorem letImpl_threw_throwing_derived (c : LetCpo) (nf : LetNoexceptFacts) (fn argsTy sndr receiverTy : Ty)
    (datumsTys : List Ty) (datums : List Val) (e : Exn) (st : LetState)
    (h3 : nf.connectNoexcept sndr receiverTy = false) :
    letImpl c c.setTag datums (.threw e)
        (letNothrow nf fn argsTy sndr receiverTy datumsTys) st =
      ({ st with ops := some none }, [.completion .setError [.exn e]]) := by
  rw [letNothrow_eq_false (Or.inr (Or.inr h3))]
  exact letImpl_setCpo_threw_throwing rfl c datums e st

end CppStd.Exec.Part02
