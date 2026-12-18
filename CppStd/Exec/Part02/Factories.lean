import CppStd.Exec.Part02.Connect

/-!
# Sender factories [exec.factories]

`schedule`, `just` / `just_error` / `just_stopped` and `read_env`, together
with the shared vocabulary for the adaptors that follow: tag types, the
`make-sender` shape, evaluation outcomes and the `TRY-SET-VALUE` /
`TRY-EVAL` forms of [exec.snd.expos].
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## Shared vocabulary for factories and adaptors -/

/-- Tag type entity ids of the factories and adaptors of this unit. -/
structure TagIds where
  schedule : EntityId := ⟨100⟩
  just : EntityId := ⟨101⟩
  justError : EntityId := ⟨102⟩
  justStopped : EntityId := ⟨103⟩
  readEnv : EntityId := ⟨104⟩
  writeEnv : EntityId := ⟨105⟩
  unstoppable : EntityId := ⟨106⟩
  startsOn : EntityId := ⟨107⟩
  continuesOn : EntityId := ⟨108⟩
  scheduleFrom : EntityId := ⟨109⟩
  on : EntityId := ⟨110⟩
  thenCpo : EntityId := ⟨111⟩
  uponError : EntityId := ⟨112⟩
  uponStopped : EntityId := ⟨113⟩
  letValue : EntityId := ⟨114⟩
  letError : EntityId := ⟨115⟩
  letStopped : EntityId := ⟨116⟩
  letData : EntityId := ⟨117⟩
  bulk : EntityId := ⟨118⟩
  bulkChunked : EntityId := ⟨119⟩
  bulkUnchunked : EntityId := ⟨120⟩
  whenAll : EntityId := ⟨121⟩
  whenAllWithVariant : EntityId := ⟨122⟩
  neverStopToken : EntityId := ⟨123⟩
  prop : EntityId := ⟨124⟩
  joinEnv : EntityId := ⟨125⟩
  lambda : EntityId := ⟨126⟩
  letReceiver : EntityId := ⟨127⟩
  receiver2 : EntityId := ⟨128⟩
  whenAllEnv : EntityId := ⟨129⟩
  deriving Repr, DecidableEq, Inhabited

/-- The default identities of the tag types. -/
def ids : TagIds := {}

/-- The type of a tag class with no template arguments, e.g. `just_t`. -/
def tagTy (id : EntityId) : Ty := .tpl id .nil

/-- [exec.snd.expos] `make-sender(tag, data, children...)`: the parent
sender's type is `product-type{tag, data, children...}`. -/
def makeSenderTy (tag data : Ty) (children : List Ty) : Ty :=
  .productType tag data (.ofList children)

/-- [exec.snd.expos] `product-type{ts...}`: a tuple of the decayed types
of the `ts`, stored by value. -/
def productTypeTy (ts : List Ty) : Ty := .tuple (.ofList (ts.map Ty.decay))

/-- The result of evaluating an expression that may throw: the returned
value, or the exception that was thrown. -/
inductive Outcome (α : Type) where
  | returned (a : α)
  | threw (e : Exn)
  deriving Repr, DecidableEq, Inhabited

/-- The value of an outcome, if it returned. -/
def Outcome.toOption : Outcome α → Option α
  | .returned a => some a
  | .threw _ => none

theorem Outcome.toOption_returned (α : Type) (a : α) : (Outcome.returned (α := α) a).toOption = some a := rfl

/-- [exec.snd.expos] `TRY-SET-VALUE(rcvr, expr)`: if `expr` is `noexcept`,
`set_value(rcvr, expr)`; otherwise, `set_value` or, if it throws,
`set_error(rcvr, current_exception())`. The outcome of the evaluation
determines which completion is executed. -/
def trySetValue (o : Outcome Val) : Trace :=
  match o with
  | .returned v => [.completion .setValue [v]]
  | .threw e => [.completion .setError [.exn e]]

theorem trySetValue_returned (v : Val) : trySetValue (.returned v) = [.completion .setValue [v]] := rfl

theorem trySetValue_threw (e : Exn) : trySetValue (.threw e) = [.completion .setError [.exn e]] := rfl

theorem trySetValue_completions (o : Outcome Val) :
    (trySetValue o).completions = [match o with
      | .returned v => (.setValue, [v])
      | .threw e => (.setError, [.exn e])] := by
  cases o <;> rfl

/-- `TRY-SET-VALUE` produces exactly one completion operation, which is a
value completion iff the evaluation returned. -/
theorem trySetValue_length (o : Outcome Val) : (trySetValue o).length = 1 := by
  cases o <;> rfl

/-- [exec.snd.expos] `TRY-EVAL(rcvr, expr)`: evaluates `expr` (an
expression returning `unit`, whose evaluation trace is `body` when it
returns normally); if it throws, the rest of the body is abandoned and
`set_error(rcvr, current_exception())` is completed. -/
def tryEval (o : Outcome Unit) (body : Trace) : Trace :=
  match o with
  | .returned _ => body
  | .threw e => [.completion .setError [.exn e]]

theorem tryEval_returned (body : Trace) : tryEval (.returned ()) body = body := rfl

theorem tryEval_threw (e : Exn) (body : Trace) :
    tryEval (.threw e) body = [.completion .setError [.exn e]] := rfl

/-- The `check-types` result of a `consteval` check: either it returns
normally or it throws `unspecified-exception` ([exec.snd.general]/8). -/
inductive CheckResult where
  | ok
  | throwsUnspecified
  deriving Repr, DecidableEq, Inhabited

/-! ## [exec.schedule] `execution::schedule` -/

/-- [exec.schedule]/2: `schedule(sch)` is expression-equivalent to
`sch.schedule()`; `none` when `sch.schedule()` is ill-formed. -/
def scheduleExpr (ti : TypeInfo) (sch : Ty) : Option Ty := ti.scheduleResult sch

/-- [exec.schedule]/3 Mandates: the type of `sch.schedule()` satisfies
`sender`. -/
def scheduleMandate (ti : TypeInfo) (sch : Ty) : Prop :=
  ∀ S, ti.scheduleResult sch = some S → sender ti S

/-- [exec.schedule]/3 as a requirement: violation makes the program
ill-formed. -/
def scheduleRequirement (ti : TypeInfo) (sch : Ty) : Requirement :=
  ⟨scheduleMandate ti sch, .illFormed⟩

/-- The mandate is a statement about the result type only: it is inherited
by every scheduler type with the same `schedule()` result type. -/
theorem scheduleMandate_congr (ti : TypeInfo) (sch sch' : Ty)
    (h : ti.scheduleResult sch = ti.scheduleResult sch') :
    scheduleMandate ti sch ↔ scheduleMandate ti sch' := by
  unfold scheduleMandate; rw [h]

/-! ## [exec.just] `execution::just`, `just_error`, `just_stopped` -/

/-- The three synchronous sender factories of [exec.just]. -/
inductive JustCpo where
  | just
  | justError
  | justStopped
  deriving Repr, DecidableEq, Inhabited

/-- The tag type `decayed-typeof<just-cpo>` of each factory. -/
def JustCpo.tag (c : JustCpo) : Ty :=
  match c with
  | .just => tagTy ids.just
  | .justError => tagTy ids.justError
  | .justStopped => tagTy ids.justStopped

/-- [exec.just]/2: `set-cpo` for `just`, `just_error` and `just_stopped`
is `set_value`, `set_error` and `set_stopped`. -/
def JustCpo.setTag (c : JustCpo) : CompletionTag :=
  match c with
  | .just => .setValue
  | .justError => .setError
  | .justStopped => .setStopped

/-- [exec.just]/2: `just_error(ts...)` requires one argument and
`just_stopped()` none; `just` accepts any pack. -/
def JustCpo.arityOk (c : JustCpo) (n : Nat) : Bool :=
  match c with
  | .justError => n == 1
  | .justStopped => n == 0
  | .just => true

/-- [exec.just]/2: `just-cpo(ts...)` is ill-formed if `(movable-value<Ts>
&& ...)` is `false` or the arity is wrong; otherwise well-formed. -/
def justWellFormed (ti : TypeInfo) (c : JustCpo) (Ts : List Ty) : Bool :=
  Ts.all ti.movableValue && c.arityOk Ts.length

/-- [exec.just]/2: otherwise, `just-cpo(ts...)` is expression-equivalent to
`make-sender(just-cpo, product-type{ts...})`: a parent with the tag, the
decayed datums as data and no children. -/
def justExpr (c : JustCpo) (Ts : List Ty) : Ty :=
  makeSenderTy c.tag (productTypeTy Ts) []

theorem justExpr_tag (c : JustCpo) (Ts : List Ty) (ti : TypeInfo) : tagOf ti (justExpr c Ts) = some c.tag := rfl

/-- [exec.just]/2: `impls-for<just-cpo>::start` is
`[](auto& state, auto& rcvr) noexcept { auto& [...ts] = state;
set-cpo(std::move(rcvr), std::move(ts)...); }`: the operation completes
synchronously with the datums. -/
def justStart (c : JustCpo) (vs : List Val) : Trace := [.completion c.setTag vs]

/-- The completion happens synchronously in `start`: the whole trace of
the operation is the single completion operation. -/
theorem justStart_length (c : JustCpo) (vs : List Val) : (justStart c vs).length = 1 := rfl

theorem justStart_completions (c : JustCpo) (vs : List Val) :
    (justStart c vs).completions = [(c.setTag, vs)] := rfl

/-- [exec.just]/1: `just` completes with a value completion carrying the
datums. -/
theorem justStart_just (vs : List Val) : justStart .just vs = [.completion .setValue vs] := rfl

/-- [exec.just]/1: `just_error(e)` completes with an error completion
carrying `e`. -/
theorem justStart_justError (v : Val) : justStart .justError [v] = [.completion .setError [v]] := rfl

/-- [exec.just]/1: `just_stopped()` completes with a stopped completion. -/
theorem justStart_justStopped : justStart .justStopped [] = [.completion .setStopped []] := rfl

/-- The arity rule of [exec.just]/2: `just_error` with exactly one datum and
`just_stopped` with none are well-formed; `just` with any pack. -/
example (ti : TypeInfo) (h : ti.movableValue (.fund .int)) : justWellFormed ti .justError [.fund .int] := by
  simp [justWellFormed, JustCpo.arityOk, h]

example (ti : TypeInfo) : ¬ justWellFormed ti .justStopped [.fund .int] := by
  simp [justWellFormed, JustCpo.arityOk]

/-! ## [exec.read.env] `execution::read_env` -/

/-- [exec.read.env]/2: `read_env(q)` is expression-equivalent to
`make-sender(read_env, q)`. -/
def readEnvExpr (q : Ty) : Ty := makeSenderTy (tagTy ids.readEnv) q []

/-- [exec.read.env]/3: `impls-for<read_env>::start` is
`[](auto query, auto& rcvr) noexcept { TRY-SET-VALUE(rcvr, query(get_env(rcvr))); }`.
`o` is the outcome of evaluating `query(get_env(rcvr))`. -/
def readEnvStart (o : Outcome Val) : Trace := trySetValue o

/-- [exec.read.env]/1: the operation completes synchronously. -/
theorem readEnvStart_length (o : Outcome Val) : (readEnvStart o).length = 1 := trySetValue_length o

/-- [exec.read.env]/1: when the query returns, the value completion result
is the value read from the receiver's environment. -/
theorem readEnvStart_returned (v : Val) : readEnvStart (.returned v) = [.completion .setValue [v]] := rfl

/-- When the query throws, the error completion carries the exception. -/
theorem readEnvStart_threw (e : Exn) : readEnvStart (.threw e) = [.completion .setError [.exn e]] := rfl

/-- [exec.read.env]/5 `check-types<Sndr, Env>`: throws
`unspecified-exception` if `Q()(env)` is ill-formed or has type `void`,
where `Q` is `decay_t<data-type<Sndr>>`. `applyQ Q env` is `none` when
`Q()(env)` is ill-formed, otherwise `some` its type. -/
def readEnvCheckTypes (ti : TypeInfo) (applyQ : Ty → Ty → Option Ty) (Sndr envTy : Ty) : CheckResult :=
  match ti.dataType Sndr with
  | none => .throwsUnspecified
  | some q =>
    match applyQ q.decay envTy with
    | none => .throwsUnspecified
    | some .void => .throwsUnspecified
    | some _ => .ok

theorem readEnvCheckTypes_ok (ti : TypeInfo) (applyQ : Ty → Ty → Option Ty) (Sndr envTy Q : Ty)
    (hd : ti.dataType Sndr = some Q) (hq : applyQ Q.decay envTy = some (.fund .int)) :
    readEnvCheckTypes ti applyQ Sndr envTy = .ok := by simp [readEnvCheckTypes, hd, hq]

theorem readEnvCheckTypes_void (ti : TypeInfo) (applyQ : Ty → Ty → Option Ty) (Sndr envTy Q : Ty)
    (hd : ti.dataType Sndr = some Q) (hq : applyQ Q.decay envTy = some .void) :
    readEnvCheckTypes ti applyQ Sndr envTy = .throwsUnspecified := by simp [readEnvCheckTypes, hd, hq]

theorem readEnvCheckTypes_illFormed (ti : TypeInfo) (applyQ : Ty → Ty → Option Ty) (Sndr envTy Q : Ty)
    (hd : ti.dataType Sndr = some Q) (hq : applyQ Q.decay envTy = none) :
    readEnvCheckTypes ti applyQ Sndr envTy = .throwsUnspecified := by simp [readEnvCheckTypes, hd, hq]

end CppStd.Exec.Part02
