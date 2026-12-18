import CppStd.Exec.Part02.Domain

/-!
# [exec.getcomplsigs] `execution::get_completion_signatures`

The consteval function that computes the completion signatures of a sender
in an environment. Its result is a `ComplSigsOutcome`: a set of signatures,
or an exception (`dependent_sender_error` for a dependent sender, an
unspecified exception for a type error).
-/

namespace CppStd.Exec.Part02

variable (ti : TypeInfo)

/-- [exec.getcomplsigs]/1: `CHECKED-COMPLSIGS(e)` is `e` if `e` is a core
constant expression whose type satisfies `valid-completion-signatures`;
otherwise it is `(e, throw except, completion_signatures())`, which exits
with the exception `except` (an unspecified type derived from
`std::exception`, not from `dependent_sender_error`). -/
def checkedComplSigs (e : Option Ty) : ComplSigsOutcome :=
  match e.bind completionSignaturesArgs with
  | some cs => .sigs cs
  | none => .throwsUnspecified

/-- [exec.getcomplsigs]/1: `get-complsigs<Sndr, Env...>()` is
`remove_reference_t<Sndr>::template get_completion_signatures<Sndr, Env...>()`;
`none` when ill-formed. -/
def getComplSigs (S : Ty) (envs : List Ty) : Option Ty :=
  ti.memberGetComplSigs S envs

/-- [exec.getcomplsigs]/1: `NewSndr` is `Sndr` if `Env` is an empty pack,
otherwise `decltype(transform_sender(declval<Sndr>(), declval<Env>()...))`.
The fuel bounds the recursion of `transform_sender` ([exec.snd.transform]/2). -/
def newSndr (fuel : Nat) (S : Ty) (envs : List Ty) : Ty :=
  match envs with
  | [] => S
  | envTy :: _ => (transformSender ti fuel S envTy).1

/-- [exec.getcomplsigs]/2 Constraints: `sizeof...(Env) <= 1`; otherwise the
call is ill-formed. -/
def getCompletionSignaturesWellFormed (envs : List Ty) : Bool := envs.length ≤ 1

/-- The awaitable fallback: `completion_signatures<SET-VALUE-SIG(await-result-
type<NewSndr, env-promise<Env>...>), set_error_t(exception_ptr),
set_stopped_t()>`. -/
def awaitableSigs (V : Ty) : List Sig :=
  [setValueSigOf V, (.setError, [.exceptionPtr]), (.setStopped, [])]

/-- [exec.getcomplsigs]/1–3 Effects: `return e` where `e` is the first
well-formed expression among
`CHECKED-COMPLSIGS(get-complsigs<NewSndr, Env...>())`,
`CHECKED-COMPLSIGS(get-complsigs<NewSndr>())`,
the awaitable completion signatures if `NewSndr` is awaitable, and
otherwise `(throw dependent-sender-error(), completion_signatures())` when
`Env` is empty, else `(throw except, completion_signatures())`. `none` when
the constraints are not satisfied. -/
def getCompletionSignatures (fuel : Nat) (S : Ty) (envs : List Ty) : Option ComplSigsOutcome :=
  if envs.length ≤ 1 then
    let S' := newSndr ti fuel S envs
    match getComplSigs ti S' envs with
    | some e => some (checkedComplSigs (some e))
    | none =>
      match getComplSigs ti S' [] with
      | some e => some (checkedComplSigs (some e))
      | none =>
        if ti.isAwaitable S' (envs.map (Ty.envPromise)) then
          some (.sigs (awaitableSigs ((ti.awaitResultType S' (envs.map Ty.envPromise)).getD .void)))
        else if envs.isEmpty then some .throwsDependent
        else some .throwsUnspecified
  else none

/-- `completion_signatures_of_t<Sndr, Env...>` ([exec.cmplsig]/9): the type
of `get_completion_signatures<Sndr, Env...>()`, when that is a constant
expression naming a specialization of `completion_signatures`. -/
def completionSignaturesOf (fuel : Nat) (S : Ty) (envs : List Ty) : Option (List Sig) :=
  match getCompletionSignatures ti fuel S envs with
  | some (.sigs cs) => some cs
  | _ => none

/-- [exec.snd.concepts]/1: `is-dependent-sender-helper<Sndr>()` is `true` iff
`get_completion_signatures<Sndr>()` throws `dependent_sender_error`. -/
def isDependentSenderHelper (fuel : Nat) (S : Ty) : Bool :=
  getCompletionSignatures ti fuel S [] == some .throwsDependent

/-- The awaitable fallback is taken exactly when the member lookup fails and
the sender is awaitable in the environment's promise. -/
theorem getCompletionSignatures_awaitable (fuel : Nat) (S : Ty) (envs : List Ty)
    (h : envs.length ≤ 1) (h₁ : getComplSigs ti (newSndr ti fuel S envs) envs = none)
    (h₂ : getComplSigs ti (newSndr ti fuel S envs) [] = none)
    (h₃ : ti.isAwaitable (newSndr ti fuel S envs) (envs.map Ty.envPromise)) :
    getCompletionSignatures ti fuel S envs =
      some (.sigs (awaitableSigs ((ti.awaitResultType (newSndr ti fuel S envs) (envs.map Ty.envPromise)).getD .void))) := by
  simp only [getCompletionSignatures, h, h₁, h₂, h₃, ite_true]

/-- With an empty pack and a non-awaitable sender lacking the member, the
function throws `dependent_sender_error` ([exec.getcomplsigs]/3, fourth
bullet). -/
theorem getCompletionSignatures_dependent (fuel : Nat) (S : Ty)
    (h₁ : getComplSigs ti S [] = none)
    (h₃ : ¬ ti.isAwaitable S []) :
    getCompletionSignatures ti fuel S [] = some .throwsDependent := by
  simp only [getCompletionSignatures, newSndr, h₁, h₃, List.map_nil, List.isEmpty_nil]
  simp

/-- With a non-empty pack and a non-awaitable sender lacking the member, the
function throws the unspecified exception ([exec.getcomplsigs]/3, last
bullet). -/
theorem getCompletionSignatures_unspecified (fuel : Nat) (S : Ty) (envTy : Ty)
    (h₁ : getComplSigs ti (newSndr ti fuel S [envTy]) [envTy] = none)
    (h₂ : getComplSigs ti (newSndr ti fuel S [envTy]) [] = none)
    (h₃ : ¬ ti.isAwaitable (newSndr ti fuel S [envTy]) [Ty.envPromise envTy]) :
    getCompletionSignatures ti fuel S [envTy] = some .throwsUnspecified := by
  simp only [getCompletionSignatures, h₁, h₂, h₃, List.map_cons, List.map_nil,
    List.isEmpty_cons]
  simp

/-- [exec.getcomplsigs]/3: with more than one environment the call is
ill-formed. -/
theorem getCompletionSignatures_tooManyEnvs (fuel : Nat) (S a b : Ty) :
    getCompletionSignatures ti fuel S [a, b] = none := by
  simp [getCompletionSignatures]

/-- [exec.getcomplsigs]/4: given a type `Env`, if
`completion_signatures_of_t<Sndr>` and `completion_signatures_of_t<Sndr, Env>`
are both well-formed, the former shall be a superset of the latter, the
difference corresponding to error or stopped completion operations. -/
def SupersetRule (cs₀ cs : List Sig) : Prop :=
  (∀ s ∈ cs, s ∈ cs₀) ∧ ∀ s ∈ cs₀, s ∉ cs → s.1 ≠ .setValue

theorem supersetRule_refl (cs : List Sig) : SupersetRule cs cs :=
  ⟨fun _ h => h, fun _ hs h => absurd hs h⟩

/-- [exec.getcomplsigs]/5: if the sender or its operation state cause the
completion function `CSO` to be potentially evaluated with arguments of the
given types, there shall be a `Sig` in `Sigs` with
`MATCHING-SIG(decayed-typeof<CSO>(decltype(args)...), Sig)`. -/
def AllCompletionsMatched (sigs : List Sig)
    (evaluated : List (CompletionTag × List Ty)) : Prop :=
  ∀ op ∈ evaluated, ∃ sig ∈ sigs, matchingSig (op.1, op.2.map ti.decayTy) sig = true

/-- Non-error, non-stopped signatures of a set. -/
theorem supersetRule_value_sigs (cs₀ cs : List Sig) (h : SupersetRule cs₀ cs)
    (s : Sig) (hs : s ∈ cs) : s ∈ cs₀ := h.1 s hs

end CppStd.Exec.Part02
