import CppStd.Exec.Part02.GetComplSigs

/-!
# [exec.snd.concepts] Sender concepts

The concepts `sender`, `sender_in`, `dependent_sender`, `sender-to` and the
exposition-only concepts of the subclause, as predicates over a `TypeInfo`.
-/

namespace CppStd.Exec.Part02

variable (ti : TypeInfo)

/-! ## Synopsis -/

/-- [exec.snd.concepts]/1: `is-sender<Sndr>` is
`derived_from<typename Sndr::sender_concept, sender_tag>`. -/
def isSenderConcept (S : Ty) : Bool := ti.hasSenderTag S

/-- [exec.snd.concepts]/1: `enable-sender<Sndr>` is `is-sender<Sndr>` or
`is-awaitable<Sndr, env-promise<env<>>>` ([exec.awaitable]). -/
def enableSenderConcept (S : Ty) : Bool :=
  isSenderConcept ti S || ti.isAwaitable S [.envPromise .env]

/-- [exec.snd.concepts]/1: `enable_sender<Sndr>` is
`enable-sender<remove_cvref_t<Sndr>>`. -/
def enableSender (S : Ty) : Bool := enableSenderConcept ti S.decay

/-- [exec.snd.concepts]/1: `sender<Sndr>`:
`enable_sender<remove_cvref_t<Sndr>>`, `get_env(sndr)` queryable,
`move_constructible<remove_cvref_t<Sndr>>` and
`constructible_from<remove_cvref_t<Sndr>, Sndr>`. -/
def sender (S : Ty) : Bool := enableSender ti S && ti.senderSyntax S.decay

/-- [exec.snd.concepts]/1: `is-constant<X>` is the concept `true`; its only
content is that `X` is a valid template argument, i.e. the expression is
well-formed. -/
def isConstant (b : Bool) : Prop := b = true

/-- [exec.snd.concepts]/1: `sender_in<Sndr, Env...>` is `sender<Sndr>`,
`sizeof...(Env) <= 1`, every `Env` queryable, and
`is-constant<get_completion_signatures<Sndr, Env...>()>`. The last conjunct
holds exactly when the consteval call is well-formed, which the first
conditions already imply; the definition keeps the explicit well-formedness. -/
def senderIn (fuel : Nat) (S : Ty) (envs : List Ty) : Bool :=
  sender ti S && envs.length ≤ 1 && envs.all ti.queryable &&
    (getCompletionSignatures ti fuel S envs).isSome

/-- [exec.snd.concepts]/1: `dependent_sender<Sndr>` is `sender<Sndr>` and
`bool_constant<is-dependent-sender-helper<Sndr>()>::value`. -/
def dependentSender (fuel : Nat) (S : Ty) : Bool :=
  sender ti S && isDependentSenderHelper ti fuel S

/-- [exec.connect]/6: `connect(sndr, rcvr)` is well-formed if the member
`new_sndr.connect(rcvr)` is, or if `connect-awaitable(new_sndr, rcvr)` is:
`new_sndr` awaitable in `connect-awaitable-promise` and `rcvr` a receiver of
the awaitable completion signatures. -/
def connectWellFormed (fuel : Nat) (S R : Ty) : Bool :=
  (ti.connectRvalueWF (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1) (ti.decayTy R)).isSome ||
    (ti.isAwaitable (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1) [.connectAwaitablePromise] &&
      ti.receiverOf (ti.decayTy R) (awaitableSigs ((ti.awaitResultType
        (ti.decayTy (transformSender ti fuel S (ti.envOf R)).1) [.connectAwaitablePromise]).getD .void)))

/-- [exec.snd.concepts]/1: `sender-to<Sndr, Rcvr>` is
`sender_in<Sndr, env_of_t<Rcvr>>`,
`receiver-of<Rcvr, completion_signatures_of_t<Sndr, env_of_t<Rcvr>>>` and
`connect(sndr, rcvr)` well-formed. -/
def senderTo (fuel : Nat) (S R : Ty) : Bool :=
  senderIn ti fuel S [ti.envOf R] &&
    (match completionSignaturesOf ti fuel S [ti.envOf R] with
      | some cs => ti.receiverOf R cs
      | none => false) &&
    connectWellFormed ti fuel S R

/-! ## Non-dependent senders and permissible completions -/

/-- [exec.snd.concepts]/2: `Sndr` is a non-dependent sender if
`sender<Sndr>` is `true` and `dependent_sender<Sndr>` is `false`. -/
def NonDependentSender (fuel : Nat) (S : Ty) : Prop :=
  sender ti S = true ∧ dependentSender ti fuel S = false

theorem nonDependentSender_iff (fuel : Nat) (S : Ty) :
    NonDependentSender ti fuel S ↔ sender ti S = true ∧ isDependentSenderHelper ti fuel S = false := by
  simp only [NonDependentSender, dependentSender, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h1 (by simp [h2])
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩

/-- [exec.snd.concepts]/3: a completion operation is a permissible completion
for `Sndr` and `Env` if its completion signature appears in the argument
list of `completion_signatures_of_t<Sndr, Env>`. -/
def Permissible (fuel : Nat) (S envTy : Ty) (op : Sig) : Prop :=
  ∃ cs, completionSignaturesOf ti fuel S [envTy] = some cs ∧ op ∈ cs

/-- [exec.snd.concepts]/3: `Sndr` and `Env` model `sender_in<Sndr, Env>` if
all completion operations that connecting `sndr` to `rcvr` and starting the
resulting operation state potentially evaluates are permissible. The
potentially evaluated operations are those of the default implementation
([exec.snd.general]/2). -/
def ModelsSenderIn (fuel : Nat) (S envTy : Ty) (evaluated : List Sig) : Prop :=
  senderIn ti fuel S [envTy] = true ∧ ∀ op ∈ evaluated, Permissible ti fuel S envTy op

theorem modelsSenderIn_all (fuel : Nat) (S envTy : Ty) (evaluated : List Sig)
    (h : ModelsSenderIn ti fuel S envTy evaluated) (cs : List Sig)
    (hcs : completionSignaturesOf ti fuel S [envTy] = some cs) :
    ∀ op ∈ evaluated, op ∈ cs := by
  intro op hop
  obtain ⟨cs', h1, h2⟩ := h.2 op hop
  rw [Option.some.inj (h1.symm.trans hcs)] at h2
  exact h2

/-! ## Remarks on `enable_sender` specializations -/

/-- [exec.snd.concepts]/4: a program-defined specialization of `enable_sender`.
Users may specialize it for cv-unqualified program-defined types; it shall be
usable in constant expressions and have type `const bool`. -/
structure EnableSenderSpecialization where
  /-- The cv-unqualified program-defined type specialized for. -/
  T : Ty
  /-- The value of the specialization. -/
  value : Bool
  /-- Whether the specialization is usable in constant expressions. -/
  usableInConstantExpressions : Bool
  /-- Whether it has type `const bool`. -/
  isConstBool : Bool
  deriving Repr

/-- The "shall" of [exec.snd.concepts]/4. -/
def EnableSenderSpecialization.requirement (s : EnableSenderSpecialization) : Prop :=
  s.usableInConstantExpressions = true ∧ s.isConstBool = true

/-- The permission of [exec.snd.concepts]/4: the specialization is permitted
to select `true` for a type that models `sender` and `false` for one that
does not. -/
def EnableSenderSpecialization.permitted (ti : TypeInfo) (s : EnableSenderSpecialization) : Prop :=
  s.T = s.T.removeCV ∧ (s.value = true → sender ti s.T = true) ∧ (s.value = false → sender ti s.T = false)

/-! ## `sender-of` and `sender-in-of` -/

/-- [exec.snd.concepts]/5: `gather-signatures<set_value_t, CS, value-signature,
type_identity_t>`: the unique `set_value_t(Ts...)` signature of `cs`, if
there is exactly one. -/
def gatheredValueSignature (cs : List Sig) : Option Sig :=
  match gatherSignatures .setValue cs (fun ts => some (valueSignature ts)) typeIdentity with
  | some (.fn (.completionTag .setValue) args) => some (.setValue, args.toList)
  | _ => none

/-- `gather-signatures<Tag, cs, Tuple, type_identity_t>` is well-formed only
when `cs` has exactly one signature with tag `Tag` ([exec.cmplsig]/3). -/
theorem gatherSignatures_typeIdentity_unique (tag : CompletionTag) (cs : List Sig)
    (tuple : List Ty → Option Ty) (v : Ty)
    (h : gatherSignatures tag cs tuple typeIdentity = some v) :
    ∃ sig, cs.filter (·.1 == tag) = [sig] ∧ tuple sig.2 = some v := by
  simp only [gatherSignatures] at h
  split at h
  · rename_i tuples hm
    cases tuples with
    | nil => simp [typeIdentity] at h
    | cons t ts =>
      cases ts with
      | cons t' ts' => simp [typeIdentity] at h
      | nil =>
        simp only [typeIdentity, Option.some.injEq] at h
        subst h
        cases hf : cs.filter (·.1 == tag) with
      | nil => simp [mapMO, hf] at hm
      | cons sig rest =>
        cases rest with
        | cons sig' rest' =>
          have hlen := mapMO_length _ _ _ hm
          simp [hf] at hlen
        | nil =>
          refine ⟨sig, rfl, ?_⟩
          simp only [hf, List.map_cons, List.map_nil, mapMO] at hm
          split at hm
          · rename_i b hb
            simp only [Option.some.injEq, List.singleton_inj] at hm
            rw [hb, hm]
          · simp at hm
  · exact absurd h (by simp)

theorem gatheredValueSignature_unique (cs : List Sig) (s : Sig)
    (h : gatheredValueSignature cs = some s) : countOf .setValue cs = 1 := by
  simp only [gatheredValueSignature] at h
  split at h
  · rename_i t hg
    obtain ⟨sig, hf, _⟩ := gatherSignatures_typeIdentity_unique _ cs _ _ hg
    simp only [countOf, hf, List.length_singleton]
  · exact absurd h (by simp)

/-- [exec.snd.concepts]/5: `sender-in-of-impl<Sndr, SetValue, Env...>` is
`sender_in<Sndr, Env...>` and `MATCHING-SIG(SetValue, gathered-signatures<
set_value_t, completion_signatures_of_t<Sndr, Env...>, value-signature,
type_identity_t>)`. -/
def senderInOfImpl (fuel : Nat) (S setValue : Ty) (envs : List Ty) : Bool :=
  senderIn ti fuel S envs &&
    match completionSignaturesOf ti fuel S envs with
    | some cs =>
      match setValue with
        | .fn (.completionTag .setValue) args =>
          (gatheredValueSignature cs).map (fun s => matchingSig (.setValue, args.toList) s) |>.getD false
        | _ => false
    | none => false

/-- [exec.snd.concepts]/5: `sender-in-of<Sndr, Env, Values...>` is
`sender-in-of-impl<Sndr, set_value_t(Values...), Env>`. -/
def senderInOf (fuel : Nat) (S envTy : Ty) (values : List Ty) : Bool :=
  senderInOfImpl ti fuel S (valueSignature values) [envTy]

/-- [exec.snd.concepts]/5: `sender-of<Sndr, Values...>` is
`sender-in-of-impl<Sndr, set_value_t(Values...)>`. -/
def senderOf (fuel : Nat) (S : Ty) (values : List Ty) : Bool :=
  senderInOfImpl ti fuel S (valueSignature values) []

/-- A `sender-of<Sndr, Values...>` has exactly one value completion signature
([exec.snd.concepts]/5). -/
theorem senderOf_unique_value_sig (fuel : Nat) (S : Ty) (values : List Ty)
    (h : senderOf ti fuel S values = true) (cs : List Sig)
    (hcs : completionSignaturesOf ti fuel S [] = some cs) :
    countOf .setValue cs = 1 := by
  simp only [senderOf, senderInOfImpl, valueSignature, hcs, Bool.and_eq_true_iff] at h
  obtain ⟨_, hm⟩ := h
  cases hg : gatheredValueSignature cs with
  | none => rw [hg] at hm; simp at hm
  | some s =>
    rw [hg] at hm
    simp only [Option.map_some, Option.getD_some] at hm
    exact gatheredValueSignature_unique cs s hg

/-- [exec.snd.concepts]/5: the unique value signature of a `sender-of` matches
`set_value_t(Values...)` up to rvalue references (`MATCHING-SIG`). -/
theorem senderOf_matching (fuel : Nat) (S : Ty) (values : List Ty)
    (h : senderOf ti fuel S values = true) (s : Sig)
    (hg : gatheredValueSignature (match completionSignaturesOf ti fuel S [] with
      | some cs => cs | none => []) = some s) :
    s.2.map Ty.rref = values.map Ty.rref := by
  simp only [senderOf, senderInOfImpl, valueSignature, Bool.and_eq_true_iff] at h
  obtain ⟨_, hm⟩ := h
  cases hcs : completionSignaturesOf ti fuel S [] with
  | none =>
    simp only [hcs] at hg
    simp [gatheredValueSignature, gatherSignatures, mapMO, typeIdentity] at hg
  | some cs =>
    simp only [hcs] at hm hg
    cases hgs : gatheredValueSignature cs with
    | none => rw [hgs] at hg; simp at hg
    | some s' =>
      rw [hgs] at hm hg
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [Option.map_some, Option.getD_some, matchingSig, Bool.and_eq_true_iff, beq_iff_eq, TyList.toList_ofList] at hm
      exact hm.2.symm

/-! ## `tag_of_t`, `sender-for` and `SET-VALUE-SIG` -/

/-- [exec.snd.concepts]/7: `sender-for<Sndr, Tag>` is `sender<Sndr>` and
`same_as<tag_of_t<Sndr>, Tag>`. -/
def senderFor (S Tag : Ty) : Bool := sender ti S && tagOf ti S == some Tag

/-- [exec.snd.concepts]/8: `SET-VALUE-SIG(T)`, see `setValueSigOf` and its
lemmas in `Basic.lean`. -/
theorem setValueSigOf_of_nonvoid (T : Ty) (h : ¬ sameIgnoringCV T .void) :
    setValueSigOf T = (.setValue, [T]) := by
  simp only [setValueSigOf_eq, h]
  simp

/-! ## Library-provided senders -/

/-- [exec.snd.concepts]/9: library-provided sender types always expose a
member `connect` accepting an rvalue sender, and expose one accepting an
lvalue sender iff they model `copy_constructible`. -/
def LibrarySenderConnectOverloads (S : Ty) : Prop :=
  (∀ R, (ti.connectRvalueWF S R).isSome) ∧
    (∀ R, (ti.connectLvalueWF S R).isSome ↔ ti.copyConstructible S = true)

end CppStd.Exec.Part02
