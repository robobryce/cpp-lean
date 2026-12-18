import CppStd.Exec.Part02.Basic

/-!
# [exec.awaitable] Awaitable helpers

The `co_await` machinery of [expr.await] is abstracted into `AwaiterInfo`;
the exposition-only concepts `is-awaiter` and `is-awaitable`, the
`await-result-type` alias, and the exposition-only class templates
`with-await-transform` and `env-promise` are defined over it.
-/

namespace CppStd.Exec.Part02

/-! ## Awaitables -/

/-- [exec.awaitable]/3: `await-suspend-result<T>` is `true` iff `T` is `void`,
`bool`, or a specialization of `coroutine_handle`. -/
def awaitSuspendResult : Ty → Bool
  | .void | .bool => true
  | .coroutineHandle _ => true
  | .cv _ t => awaitSuspendResult t
  | _ => false

/-- [exec.awaitable]/3: `is-awaiter<A, Promise...>`: `a.await_ready()` is
well-formed with contextual conversion to `bool`, `a.await_suspend(h)` has
an `await-suspend-result` type for every promise, and `a.await_resume()` is
well-formed. -/
def isAwaiter (ai : AwaiterInfo) (A : Ty) (_promises : List Ty) : Bool :=
  ai.awaitReady A && ((ai.awaitSuspendResult A).map awaitSuspendResult).getD false &&
    (ai.awaitResume A).isSome

/-- [exec.awaitable]/3: `is-awaitable<C, Promise...>`:
`GET-AWAITER(fc(), p...)` satisfies `is-awaiter<Promise...>` where `fc` is
a function returning `C` and `p` are the promises. -/
def awaiterIsAwaitable (ai : AwaiterInfo) (C : Ty) (promises : List Ty) : Bool :=
  (ai.getAwaiter C promises).map (fun A => isAwaiter ai A promises) |>.getD false

/-- [exec.awaitable]/4: `await-result-type<C, Promise...>` is
`decltype(GET-AWAITER(c, p).await_resume())`, and `await-result-type<C>` the
same without a promise. -/
def awaiterResultType (ai : AwaiterInfo) (C : Ty) (promises : List Ty) : Option Ty :=
  (ai.getAwaiter C promises).bind ai.awaitResume

variable (ti : TypeInfo)

/-- The `is-awaitable` concept of a `TypeInfo`, from its `AwaiterInfo`. -/
def TypeInfo.isAwaitable (ti : TypeInfo) (C : Ty) (promises : List Ty) : Bool :=
  awaiterIsAwaitable ti.awaiters C promises

/-- [exec.awaitable]/1: for [exec], an awaitable is an expression that would
be well-formed as the operand of a `co_await` expression within a given
context (a pack of promise types). The sender concepts recognize awaitables
as senders ([exec.snd.concepts]/1 `enable-sender`). -/
def Awaitable (ai : AwaiterInfo) (C : Ty) (promises : List Ty) : Prop :=
  awaiterIsAwaitable ai C promises = true


/-- The `await-result-type` alias of a `TypeInfo`. -/
def TypeInfo.awaitResultType (ti : TypeInfo) (C : Ty) (promises : List Ty) : Option Ty :=
  awaiterResultType ti.awaiters C promises

/-- `o.getD false = true` iff `o` is `some true`. -/
theorem getD_false_eq_true (o : Option Bool) : o.getD false = true ↔ o = some true := by
  cases o with
  | none => simp
  | some b => cases b <;> simp

theorem isAwaiter_eq_true (ai : AwaiterInfo) (A : Ty) (promises : List Ty) :
    isAwaiter ai A promises = true ↔ ai.awaitReady A = true ∧
      ((ai.awaitSuspendResult A).map awaitSuspendResult).getD false = true ∧
      (ai.awaitResume A).isSome = true := by
  simp only [isAwaiter]
  cases h1 : ai.awaitReady A with
  | false => simp
  | true =>
    cases h2 : ((ai.awaitSuspendResult A).map awaitSuspendResult).getD false with
    | false => simp
    | true => simp

theorem isAwaitable_iff (ti : TypeInfo) (C : Ty) (promises : List Ty) :
    ti.isAwaitable C promises = true ↔
      ∃ A, ti.awaiters.getAwaiter C promises = some A ∧
        ti.awaiters.awaitReady A = true ∧
        (ti.awaiters.awaitSuspendResult A).map awaitSuspendResult = some true ∧
        (ti.awaiters.awaitResume A).isSome := by
  simp only [TypeInfo.isAwaitable, awaiterIsAwaitable]
  cases hA : ti.awaiters.getAwaiter C promises with
  | none => simp
  | some A =>
    simp only [Option.map_some, Option.getD_some, isAwaiter_eq_true, getD_false_eq_true,
      Option.some.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨A, rfl, h1, h2, h3⟩
    · rintro ⟨A', hA', h1, h2, h3⟩
      subst hA'
      exact ⟨h1, h2, h3⟩

/-- An awaitable has a well-formed `await-result-type` ([exec.awaitable]/3–4). -/
theorem awaitResultType_isSome_of_awaitable (C : Ty) (promises : List Ty)
    (h : ti.isAwaitable C promises = true) : (ti.awaitResultType C promises).isSome := by
  obtain ⟨A, hA, _, _, h3⟩ := (isAwaitable_iff ti C promises).mp h
  simp only [TypeInfo.awaitResultType, awaiterResultType, hA, Option.bind_some]
  exact h3

theorem awaitResultType_isSome_iff (C : Ty) (promises : List Ty) :
    (ti.awaitResultType C promises).isSome ↔
      ∃ A, ti.awaiters.getAwaiter C promises = some A ∧ (ti.awaiters.awaitResume A).isSome := by
  simp only [TypeInfo.awaitResultType, awaiterResultType, Option.isSome_iff_ne_none, ne_eq]
  cases hA : ti.awaiters.getAwaiter C promises with
  | none => simp
  | some A => simp

/-! ## `with-await-transform` -/

/-- [exec.awaitable]/5: `has-as-awaitable<T, Derived>`: `std::forward<T>(t).as_awaitable(p)`
  satisfies `is-awaitable<Promise&>` where `Derived` is the derived class. -/
def HasAsAwaitable (ti : TypeInfo) (T : Ty) : Bool :=
  ti.isAwaitable T [.lref .noneSuch]

/-- [exec.awaitable]/5: the two overloads of `with-await-transform<Derived>::await_transform`.
  The unconstrained overload forwards its argument; the overload constrained
  on `has-as-awaitable<T, Derived>` returns `forward<T>(value).as_awaitable(static_cast<Derived&>(*this))`. -/
inductive AwaitTransformResult where
  /-- The argument is forwarded unchanged. -/
  | forwarded
  /-- `as_awaitable` is invoked on the argument. -/
  | asAwaitable
  deriving Repr, DecidableEq

/-- [exec.awaitable]/5: overload resolution selects the `as_awaitable` overload
  if and only if `has-as-awaitable<T, Derived>` is satisfied (the unconstrained
  overload is otherwise chosen). -/
def awaitTransform (ti : TypeInfo) (T : Ty) : AwaitTransformResult :=
  if HasAsAwaitable ti T then .asAwaitable else .forwarded

theorem await_transform_asAwaitable_iff (T : Ty) :
    awaitTransform ti T = .asAwaitable ↔ HasAsAwaitable ti T = true := by
  simp [awaitTransform]

/-! ## `env-promise` -/

/-- [exec.awaitable]/6: `env-promise<Env>` derives from
`with-await-transform<env-promise<Env>>`; its members are declared but
unspecified, as it is used only for type computation. -/
structure EnvPromise where
  /-- The environment type. -/
  env : Ty
  deriving Repr, DecidableEq

/-- The promise type `env-promise<Env>` of an `EnvPromise`. -/
def EnvPromise.toTy (p : EnvPromise) : Ty := .envPromise p.env

/-- The awaitable concept in `env-promise<Env>` ([exec.snd.concepts]/1
`enable-sender` and [exec.getcomplsigs]/3). -/
def isAwaitableInEnvPromise (ti : TypeInfo) (C envTy : Ty) : Bool :=
  ti.isAwaitable C [.envPromise envTy]

end CppStd.Exec.Part02
