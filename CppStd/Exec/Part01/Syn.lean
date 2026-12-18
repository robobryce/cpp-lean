import CppStd.Exec.Part01.Sched

/-!
# [execution.syn] Header `<execution>` synopsis: exposition-only concepts and aliases
-/

namespace CppStd.Exec.Part01

/-! ## Helper concepts declared in the synopsis -/

/-- The completion signatures of `sndr` in `env`, as a signature set
(`completion_signatures_of_t<Sndr, Env>`). -/
def Sender.signaturesIn (sndr : Sender) (env : Env) : CompletionSignatures :=
  { sigs := (sndr.signaturesFor env).value?.map (·.sigs) |>.getD [] }

theorem Sender.signaturesIn_of_pure (sndr : Sender) (env : Env) (cs : CompletionSignatures)
    (h : sndr.signaturesFor env = Res.pure cs) : sndr.signaturesIn env = cs := by
  simp only [Sender.signaturesIn, h, Res.value?]
  rfl

/-- [execution.syn] `decays-to<From, To>`: `same_as<decay_t<From>, To>`. -/
def DecaysTo (decay : Ty → Ty) (f : Ty) (to : Ty) : Prop := decay f = to

/-- [execution.syn] `class-type<T>`: `decays-to<T, T> && is_class_v<T>`. -/
def ClassType (decay : Ty → Ty) (isClass : Ty → Bool) (t : Ty) : Prop :=
  DecaysTo decay t t ∧ isClass t = true

theorem ClassType.decaysTo {decay : Ty → Ty} {isClass : Ty → Bool} {t : Ty} (h : ClassType decay isClass t) :
    DecaysTo decay t t := h.1

theorem ClassType.isClass {decay : Ty → Ty} {isClass : Ty → Bool} {t : Ty} (h : ClassType decay isClass t) :
    isClass t = true := h.2

/-- [execution.syn] `forwarding-query<T>`: `forwarding_query(T{})` is `true`. -/
def ForwardingQuery (t : QueryTag) : Prop := (queryObject t).query .forwardingQuery [] = Res.pure (Value.bool true)

theorem forwardingQuery_iff (t : QueryTag) : ForwardingQuery t ↔ isForwardingTag t = true := by
  rw [ForwardingQuery, queryObject_forwarding]
  simp only [Res.pure, Option.some.injEq, Except.ok.injEq, Value.bool.injEq]

/-- [execution.syn] `stop_token_of_t<T>`: the type of `get_stop_token(declval<T>())`. -/
def stopTokenOf (env : Env) : Res StopToken :=
  Res.bind (getStopToken env) (fun v => v.asStopToken.map Res.pure |>.getD Res.illFormed)

theorem stopTokenOf_of_stopToken (env : Env) (t : StopToken)
    (h : getStopToken env = Res.pure (Value.stopToken t)) : stopTokenOf env = Res.pure t := by
  simp only [stopTokenOf, h]
  rfl

/-! ## Exposition-only types ([execution.syn]/1–/4) -/

/-- [execution.syn]/1: `variant-or-empty<Ts...>` is `variant<Us...>` (decayed, duplicates
removed) when `Ts...` is non-empty, and the exposition-only class `empty-variant` otherwise. -/
inductive VariantOrEmpty : Type where
  /-- `variant<Us...>` -/
  | variant (us : List Ty)
  /-- `empty-variant` -/
  | emptyVariant
  deriving DecidableEq

def variantOrEmpty (decay : Ty → Ty) (dedup : List Ty → List Ty) (ts : List Ty) : VariantOrEmpty :=
  if ts.isEmpty then .emptyVariant else .variant (dedup (ts.map decay))

theorem variantOrEmpty_of_nil (decay : Ty → Ty) (dedup : List Ty → List Ty) :
    variantOrEmpty decay dedup [] = .emptyVariant := by
  simp only [variantOrEmpty, List.isEmpty_nil, ite_true]

theorem variantOrEmpty_of_cons (decay : Ty → Ty) (dedup : List Ty → List Ty) (t : Ty) (ts : List Ty) :
    variantOrEmpty decay dedup (t :: ts) = .variant (dedup ((t :: ts).map decay)) := by
  simp only [variantOrEmpty, List.isEmpty_cons, Bool.false_eq_true, ite_false]

/-- [execution.syn]/2: `gather-signatures<Tag, CS, Tuple, Transform>` (used by
`single-sender-value-type`): for each signature `Tag(Args...)` in `CS`, the tuple of the
transformed argument types. -/
def gatherSignatures (cs : CompletionSignatures) (t : CompletionTag) (tuple : List Ty → Ty) (xform : Ty → Ty) :
    List Ty :=
  (cs.sigsOf t).map (fun sig => tuple (sig.args.map xform))

theorem gatherSignatures_of_none (cs : CompletionSignatures) (tuple : List Ty → Ty) (xform : Ty → Ty)
    (h : cs.sigsOf .setValue = []) (t : CompletionTag) (ht : t = .setValue) :
    gatherSignatures cs t tuple xform = [] := by
  rw [ht]
  simp only [gatherSignatures, h, List.map_nil]

/-- [execution.syn]/2: `single-sender-value-type<Sndr, Env...>`, with the well-formedness of
each candidate spelling given by `wf` (an oracle for the type machinery of `variant`, `tuple`
and `decay_t`). -/
def singleSenderValueType (wf : List Ty → Bool) (decay : Ty → Ty) (dedup : List Ty → List Ty)
    (tuple : List Ty → Ty) (cs : CompletionSignatures) : Option Ty :=
  let g1 := gatherSignatures cs .setValue tuple decay
  if wf g1 then some (.pointer (.entity 0)) else
  let g2 := gatherSignatures cs .setValue tuple decay
  if variantOrEmpty decay dedup g2 = .variant [tuple []] ∨ variantOrEmpty decay dedup g2 = .variant [] then
    some .void
  else
    let g3 := gatherSignatures cs .setValue (fun args => tuple (args.map decay)) (·)
    if wf g3 then some (.pointer (.entity 1)) else none

/-- With a first-gathering that is well-formed, the single-sender value type is the variant of
the gathered value signatures. -/
theorem singleSenderValueType_of_wf1 (wf : List Ty → Bool) (decay : Ty → Ty) (dedup : List Ty → List Ty)
    (tuple : List Ty → Ty) (cs : CompletionSignatures) (hw : wf (gatherSignatures cs .setValue tuple decay) = true) :
    singleSenderValueType wf decay dedup tuple cs = some (.pointer (.entity 0)) := by
  simp only [singleSenderValueType, hw, ite_true]

/-- [execution.syn]/3: the exposition-only concept `single-sender<Sndr, Env...>`. -/
def SingleSender (senderIn : Sender → List Env → Bool) (wf : List Ty → Bool) (decay : Ty → Ty)
    (dedup : List Ty → List Ty) (tuple : List Ty → Ty) (sndr : Sender) (envs : List Env) : Prop :=
  senderIn sndr envs = true ∧
    (singleSenderValueType wf decay dedup tuple (sndr.signaturesIn (envs.headD Env.empty))).isSome = true

/-- A sender that is `sender_in` with a well-formed first gathering is a single sender. -/
theorem singleSender_of_wf1 (senderIn : Sender → List Env → Bool) (wf : List Ty → Bool) (decay : Ty → Ty)
    (dedup : List Ty → List Ty) (tuple : List Ty → Ty) (sndr : Sender) (envs : List Env)
    (hs : senderIn sndr envs = true)
    (hw : wf (gatherSignatures (sndr.signaturesIn (envs.headD Env.empty)) .setValue tuple decay) = true) :
    SingleSender senderIn wf decay dedup tuple sndr envs :=
  ⟨hs, by rw [singleSenderValueType_of_wf1 wf decay dedup tuple _ hw]; rfl⟩

/-- [execution.syn]/4: a type satisfies and models `valid-completion-signatures` if it is a
specialization of `completion_signatures`. -/
def ValidCompletionSignatures (isSpecialization : Ty → Bool) (t : Ty) : Prop := isSpecialization t = true

/-- Every `completion_signatures` specialization is a valid-completion-signatures type. -/
theorem validCompletionSignatures_completionSignatures (specializationsOf : CompletionSignatures → Ty)
    (isSpecialization : Ty → Bool)
    (h : ∀ cs, isSpecialization (specializationsOf cs) = true) (cs : CompletionSignatures) :
    ValidCompletionSignatures isSpecialization (specializationsOf cs) := h cs

end CppStd.Exec.Part01
