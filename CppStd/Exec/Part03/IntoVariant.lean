import CppStd.Exec.Part03.Traits

/-!
# Sender adaptors: shared vocabulary ([exec.snd.expos], [exec.snd.concepts])

The adaptors of this unit (`into_variant`, `stopped_as_optional`,
`stopped_as_error`, `associate`, `spawn_future`) are specified through the
machinery of [exec.snd.expos]: a *pipeable sender adaptor object*, `make-sender`
producing a `basic-sender<Tag, Data, Child...>`, and `impls-for<Tag>` whose
members compute the completion signatures, the operation state and the
completion behaviour. This file gives the minimal local model of that
machinery: the sender as a tagged product type, the signature-level
transformation, and the completion-level behaviour of a `complete` lambda.
-/

namespace CppStd.Exec.Part03

/-- The tags of the adaptors of this unit: the `into_variant_t`,
`stopped_as_optional_t`, `stopped_as_error_t`, `associate_t` and
`spawn_future_t` tag types. -/
inductive AdaptorTag where
  /-- `into_variant_t`. -/
  | intoVariant
  /-- `stopped_as_optional_t`. -/
  | stoppedAsOptional
  /-- `stopped_as_error_t`. -/
  | stoppedAsError
  /-- `associate_t`. -/
  | associate
  /-- `spawn_future_t`. -/
  | spawnFuture
  deriving Repr, DecidableEq, Inhabited

/-- The type of a tag. -/
def AdaptorTag.toTy : AdaptorTag → Ty
  | intoVariant => .atom "into_variant_t"
  | stoppedAsOptional => .atom "stopped_as_optional_t"
  | stoppedAsError => .atom "stopped_as_error_t"
  | associate => .atom "associate_t"
  | spawnFuture => .atom "spawn_future_t"

/-- A `basic-sender<Tag, Data, Child...>` ([exec.snd.expos]): a product type
whose first element is the tag, second the data and the rest the children. -/
structure BasicSender where
  /-- `tag_of_t<Sndr>`. -/
  tag : AdaptorTag
  /-- `data-type<Sndr>`. -/
  data : Ty
  /-- `child-type<Sndr, I>` for `I = 0, 1, ...`. -/
  children : List Ty
  deriving Repr, DecidableEq

/-- [exec.snd.concepts]/2: `sender-for<Sndr, Tag>` holds when `Sndr` is a
sender whose tag is `Tag`. In this model a sender is either a basic sender
(a `Ty.atom` carrying its structure) or any other sender type; `tagOf?` is
`tag_of_t<Sndr>` and `none` when `Sndr` is not a basic sender. -/
def tagOf? : Ty → Option AdaptorTag
  | .atom n => if n = "into_variant" then some .intoVariant
               else if n = "stopped_as_optional" then some .stoppedAsOptional
               else if n = "stopped_as_error" then some .stoppedAsError
               else if n = "associate" then some .associate
               else if n = "spawn_future" then some .spawnFuture
               else none
  | _ => none

/-- `sender-for<Sndr, Tag>` with the traits `T`. -/
def senderFor (T : Traits) (S : Ty) (tag : AdaptorTag) : Bool :=
  T.sender S && tagOf? S == some tag

/-- [exec.snd.concepts]/2: `sender-for<Sndr, Tag>` implies `sender<Sndr>`. -/
theorem senderIs_of_senderFor (T : Traits) {S : Ty} {tag : AdaptorTag} (h : senderFor T S tag = true) :
    T.sender S = true := by
  simp only [senderFor, Bool.and_eq_true] at h
  exact h.1

/-- The exposition-only concept `transform_sender` result of a pipeable sender
adaptor ([exec.snd.expos] "pipeable"): the adaptor is applied to `sndr`
with the completion signature `set_value` and an environment. -/
inductive TransformResult (α : Type) where
  /-- `tag.transform_sender(set_value, sndr, env)` is ill-formed. -/
  | illFormed
  /-- The result is `not-a-sender()`: its `get_completion_signatures` throws. -/
  | notASender
  /-- The result is the given sender model. -/
  | sender (a : α)
  deriving Repr, Inhabited

/-- The `complete` lambda of `impls-for<Tag>` ([exec.snd.expos]): given the
child's completion operation, the completion performed on the parent's
receiver; `none` when the child's completion does not match the child's
completion signatures (which cannot happen for a well-formed child). -/
abbrev CompleteMap := Completion → Option Completion

/-! ## Signature-level transformations -/

/-- The `set_value_t` signature produced by `into_variant`: a `variant` of
`decayed-tuple`s of all value signatures ([exec.into.variant]/1, /6). -/
def intoVariantValueSig (cs : CompletionSignatures) : CompletionSignature :=
  ⟨.setValue, [variantOrEmpty ((valueArgLists cs).map decayedTuple)]⟩

/-- The completion signatures of the sender produced by `into_variant`: the
non-value signatures of the child, and the single value signature holding the
variant of tuples. -/
def intoVariantSigs (cs : CompletionSignatures) : CompletionSignatures :=
  ⟨(cs.sigs.filter fun s => s.tag ≠ .setValue) ++ [intoVariantValueSig cs]⟩

/-- `into_variant` yields exactly one value completion signature. -/
theorem intoVariantSigs_countOf (cs : CompletionSignatures) :
    (intoVariantSigs cs).countOf .setValue = 1 := by
  simp only [intoVariantSigs, CompletionSignatures.countOf_eq, List.countP_append, intoVariantValueSig]
  rw [List.countP_eq_length_filter, List.filter_filter]
  rw [List.filter_eq_nil_iff.mpr (fun a ha => by
    intro h
    rw [Bool.and_eq_true] at h
    have h1 := beq_iff_eq.mp h.1
    have h2 := decide_eq_true_eq.mp h.2
    exact h2 h1)]
  rfl

/-- `into_variant` preserves every error and stopped signature. -/
theorem mem_intoVariantSigs_of_not_setValue {cs : CompletionSignatures} {s : CompletionSignature}
    (h : s ∈ cs.sigs) (h' : s.tag ≠ .setValue) : s ∈ (intoVariantSigs cs).sigs := by
  simp only [intoVariantSigs, List.mem_append, List.mem_filter]
  exact Or.inl ⟨h, by simp [h']⟩

/-- `into_variant` does not add error or stopped signatures. -/
theorem mem_intoVariantSigs {cs : CompletionSignatures} {s : CompletionSignature}
    (h : s ∈ (intoVariantSigs cs).sigs) (h' : s.tag ≠ .setValue) : s ∈ cs.sigs := by
  simp only [intoVariantSigs, List.mem_append, List.mem_filter, List.mem_singleton] at h
  rcases h with ⟨hm, _⟩ | rfl
  · exact hm
  · exact absurd rfl h'

/-- A value that is the `decayed-tuple` of a completion's arguments. -/
def decayedTupleVal {ts : List Ty} (args : ArgList (.pack ts)) : Val (decayedTuple ts) :=
  .tupleVal (cast (congrArg ArgList (Ty.packMap_pack Ty.decay ts)) (Val.decayArgs args))

/-- [exec.into.variant]/6: the `complete` lambda of `impls-for<into_variant_t>`.
For a `set_value` completion it completes with
`variant_type(decayed-tuple<Args...>{args...})`, where `variant_type` is
`value_types_of_t<child-type<Sndr>, FWD-ENV-T<Rcvr>>`, a `variant` of
`decayed-tuple`s of the child's value signatures; any other completion is
forwarded unchanged. -/
def intoVariantComplete (cs : CompletionSignatures) : CompleteMap := fun c =>
  if h : c.sig.tag = .setValue ∧ c.sig ∈ cs.sigs then
    have hargs : c.sig.args ∈ valueArgLists cs :=
      List.mem_map.mpr ⟨c.sig, List.mem_filter.mpr ⟨h.2, by
        show (c.sig.tag == CompletionTag.setValue) = true
        simp [h.1]⟩, rfl⟩
    have hm : decayedTuple c.sig.args ∈ (valueArgLists cs).map decayedTuple := List.mem_map_of_mem hargs
    have hm' : decayedTuple c.sig.args ∈ ((valueArgLists cs).map decayedTuple).map Ty.decay :=
      List.mem_map.mpr ⟨_, hm, rfl⟩
    have hne : (valueArgLists cs).map decayedTuple ≠ [] := List.ne_nil_of_mem hm
    let v : Val (variantOrEmpty ((valueArgLists cs).map decayedTuple)) := by
      rw [variantOrEmpty_of_ne_nil _ hne]
      exact Val.ofMembership (xs := .pack (dedup (((valueArgLists cs).map decayedTuple).map Ty.decay)))
        (by simp only [Ty.packToList_pack]; exact mem_dedup.mpr hm') (decayedTupleVal c.args)
    some ⟨intoVariantValueSig cs, .cons v .nil⟩
  else if c.sig.tag = .setValue then none
  else some c

/-- Every completion produced by `into_variant`'s `complete` matches the
adaptor's completion signatures. -/
theorem intoVariantComplete_mem {cs : CompletionSignatures} {c c' : Completion}
    (hm : c.sig ∈ cs.sigs) (h : intoVariantComplete cs c = some c') :
    c'.sig ∈ (intoVariantSigs cs).sigs := by
  simp only [intoVariantComplete] at h
  split at h
  · cases h
    simp [intoVariantSigs]
  · split at h
    · cases h
    · cases h
      rename_i hc h1
      exact mem_intoVariantSigs_of_not_setValue hm h1

/-- Error and stopped completions pass through `into_variant` unchanged. -/
theorem intoVariantComplete_forward {cs : CompletionSignatures} {c : Completion}
    (h : c.sig.tag ≠ .setValue) : intoVariantComplete cs c = some c := by
  simp only [intoVariantComplete]
  rw [dite_eq_right (fun hc => h hc.1), ite_eq_right h]

/-- A value completion becomes a completion whose single argument is a
`variant` holding the decayed tuple of the arguments. -/
theorem intoVariantComplete_setValue {cs : CompletionSignatures} {c : Completion}
    (h : c.sig ∈ cs.sigs) (h' : c.sig.tag = .setValue) :
    (intoVariantComplete cs c).map (·.sig) = some (intoVariantValueSig cs) := by
  simp only [intoVariantComplete]
  rw [dite_eq_left ⟨h', h⟩]
  rfl

/-- [exec.into.variant]/3: `into_variant(sndr)` is ill-formed unless `Sndr`
satisfies `sender`. -/
def intoVariantWellFormed (T : Traits) (S : Ty) : Conformance :=
  if T.sender S then .wellFormed else .illFormed

/-- [exec.into.variant]/5: `impls-for<into_variant_t>::check-types<Sndr, Env...>()`
is a core constant expression unless `decay-copyable-result-datums` throws
on the child's completion signatures in `FWD-ENV-T(Env)...`. -/
def intoVariantCheckTypes (T : Traits) (childSigs : CompletionSignatures) : Conformance :=
  if decayCopyableResultDatums T.constructible childSigs then .wellFormed else .illFormed

/-- The example of [exec.into.variant]/1: a sender with value signatures
`set_value_t(int)` and `set_value_t(int, float)` is adapted to a sender whose
single value signature is `set_value_t(variant<tuple<int>, tuple<int, float>>)`. -/
example : intoVariantSigs ⟨[⟨.setValue, [.int]⟩, ⟨.setValue, [.int, .float]⟩, ⟨.setStopped, []⟩]⟩ =
    ⟨[⟨.setStopped, []⟩, ⟨.setValue, [.variantOf [.tuple (.pack [.int]), .tuple (.pack [.int, .float])]]⟩]⟩ := by
  decide

end CppStd.Exec.Part03
