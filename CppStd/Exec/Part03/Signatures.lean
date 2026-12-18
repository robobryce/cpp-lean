import CppStd.Exec.Part03.Types

/-!
# [exec.cmplsig] Completion signatures

`completion_signatures` is a type that encodes a set of completion
signatures. In this model a specialization is the structure `CompletionSignatures`
and a completion signature is `CompletionSignature`.
-/

namespace CppStd.Exec.Part03

/-! ## The `completion-signature` concept -/

/-- [exec.cmplsig]/5: a type `Fn` satisfies the exposition-only concept
`completion-signature` if and only if it is a function type whose return type
is a completion tag, with the arity that tag requires, and whose parameter
types are all object or reference types. -/
def isCompletionSignature (fn : FnType) : Bool :=
  match fn.toCompletionSignature? with
  | some sig => sig.tag.validArity sig.args && sig.args.all Ty.isObject
  | none => false

@[simp] theorem isCompletionSignature_toFnType (s : CompletionSignature) :
    isCompletionSignature s.toFnType = (s.tag.validArity s.args && s.args.all Ty.isObject) := by
  simp [isCompletionSignature, FnType.toCompletionSignature?, CompletionSignature.toFnType]

/-- Every completion signature with a valid arity and object argument types
is a `completion-signature`. -/
theorem isCompletionSignature_of_valid (s : CompletionSignature)
    (h : s.tag.validArity s.args = true) (h' : s.args.all Ty.isObject = true) :
    isCompletionSignature s.toFnType = true := by
  simp [isCompletionSignature_toFnType, h, h']

/-- A `set_value_t(Vs...)` signature is a `completion-signature` whenever the
`Vs` are object or reference types ([exec.cmplsig]/5, first bullet). -/
theorem isCompletionSignature_setValue (vs : List Ty) (h : vs.all Ty.isObject = true) :
    isCompletionSignature ⟨.completionTag .setValue, vs⟩ = true :=
  isCompletionSignature_of_valid ⟨.setValue, vs⟩ rfl h

/-- A `set_error_t(Err)` signature is a `completion-signature` whenever `Err`
is an object or reference type ([exec.cmplsig]/5, second bullet). -/
theorem isCompletionSignature_setError (err : Ty) (h : Ty.isObject err = true) :
    isCompletionSignature ⟨.completionTag .setError, [err]⟩ = true :=
  isCompletionSignature_of_valid ⟨.setError, [err]⟩ rfl (by simp [h])

/-- `set_stopped_t()` is a `completion-signature` ([exec.cmplsig]/5, third bullet). -/
theorem isCompletionSignature_setStopped :
    isCompletionSignature ⟨.completionTag .setStopped, []⟩ = true :=
  isCompletionSignature_of_valid ⟨.setStopped, []⟩ rfl (by simp)

/-- A function type whose return type is not a completion tag is not a
completion signature. -/
theorem not_isCompletionSignature_of_ret (fn : FnType) (h : ∀ t, fn.ret ≠ Ty.completionTag t) :
    isCompletionSignature fn = false := by
  simp only [isCompletionSignature]
  cases fn with
  | mk ret params =>
    cases ret with
    | completionTag t => exact absurd rfl (h t)
    | _ => rfl

/-! ## `completion_signatures<Fns...>` -/

/-- [exec.cmplsig]/1: `completion_signatures<Fns...>` is a type that encodes a
set of completion signatures ([exec.async.ops]/3). Here it is the list of
signatures `Fns...`, in order. -/
structure CompletionSignatures where
  /-- The signatures `Fns...`. -/
  sigs : List CompletionSignature
  deriving Repr, DecidableEq, Inhabited

/-- The signatures of a sender that completes with nothing but `set_value_t()`. -/
def justSigs : CompletionSignatures := ⟨[⟨.setValue, []⟩]⟩

/-- [exec.cmplsig]/8, `completion_signatures<Fns...>::count-of(tag)`: the count
of function types in `Fns...` that are of the form `Tag(Ts...)`. -/
def CompletionSignatures.countOf (cs : CompletionSignatures) (tag : CompletionTag) : Nat :=
  (cs.sigs.filter fun s => s.tag == tag).length

/-- [exec.cmplsig]/9: for a query object `tag`, `count-of(tag)` counts the
signatures whose return type is the decayed type of `tag`. -/
theorem CompletionSignatures.countOf_eq (cs : CompletionSignatures) :
    cs.countOf tag = cs.sigs.countP fun s => s.tag == tag := by
  simp [CompletionSignatures.countOf, List.countP_eq_length_filter]

/-- [exec.cmplsig]/8, `completion_signatures<Fns...>::for-each(fn)`: applies
`fn` to each signature, in pack order. The draft's `for_each` returns `void`;
the list of results is returned here to state what it does. -/
def CompletionSignatures.forEach (cs : CompletionSignatures) (f : CompletionSignature → α) :
    List α :=
  cs.sigs.map f

theorem CompletionSignatures.countOf_cons_of_eq (s : CompletionSignature) (rest : List CompletionSignature) :
    (CompletionSignatures.mk (s :: rest)).countOf s.tag = (CompletionSignatures.mk rest).countOf s.tag + 1 := by
  simp only [countOf_eq, List.countP_cons]
  simp

theorem CompletionSignatures.countOf_cons_of_ne (s : CompletionSignature) (rest : List CompletionSignature)
    {tag : CompletionTag} (h : s.tag ≠ tag) :
    (CompletionSignatures.mk (s :: rest)).countOf tag = (CompletionSignatures.mk rest).countOf tag := by
  by_cases h' : s.tag = tag
  · exact absurd h' h
  · have e : (s.tag == tag) = false := by simp [h']
    simp only [countOf_eq, List.countP_cons, e]
    rfl

/-- [exec.cmplsig]/9: `count-of(tag)` is zero exactly when no signature has that tag. -/
theorem CompletionSignatures.countOf_eq_zero_iff (cs : CompletionSignatures) (tag : CompletionTag) :
    cs.countOf tag = 0 ↔ ∀ s ∈ cs.sigs, s.tag ≠ tag := by
  simp [countOf_eq, List.countP_eq_length_filter, List.filter_eq_nil_iff]

/-- The `type-list<Ts...>` pack of [exec.general]: `type_identity_t` for
singletons, a `tuple` of the pack otherwise (a type-level list). -/
def typeListOf (l : List Ty) : Ty := .tuple (.pack l)

@[simp] theorem typeListOf_inj {l l' : List Ty} : typeListOf l = typeListOf l' ↔ l = l' := by
  simp only [typeListOf, Ty.tuple.injEq]
  constructor
  · intro h
    have := congrArg Ty.packToList h
    rwa [Ty.packToList_pack, Ty.packToList_pack] at this
  · intro h; exact congrArg _ h

/-- `type_identity_t<T>` ([meta.transformation]): well-formed only for a
single-element pack, which it yields. -/
def typeIdentityOf : List Ty → Option Ty
  | [t] => some t
  | _ => none

/-! ## `variant-or-empty` and `gather-signatures` -/

/-- [exec.snd.general]: `variant-or-empty<Ts...>` is `variant<Us...>` with
`Us` the pack `decay_t<Ts>` with duplicate types removed, if `Ts` is non-empty;
otherwise it is the exposition-only class `empty-variant`. -/
def variantOrEmpty (ts : List Ty) : Ty :=
  if ts.isEmpty then .emptyVariant else .variantOf (dedup (ts.map Ty.decay))

@[simp] theorem variantOrEmpty_nil : variantOrEmpty [] = .emptyVariant := by
  simp [variantOrEmpty]

theorem variantOrEmpty_cons (t : Ty) (ts : List Ty) :
    variantOrEmpty (t :: ts) = .variantOf (dedup ((t :: ts).map Ty.decay)) := by
  simp [variantOrEmpty]

/-- [exec.snd.general]: the alternatives of `variant-or-empty<Ts...>` are
decayed and duplicate-free. -/
theorem variantOrEmpty_alternatives (ts : List Ty) (h : ts ≠ []) :
    (variantOrEmpty ts).variantAlternatives? = some (dedup (ts.map Ty.decay)) := by
  simp [variantOrEmpty, h, Ty.variantOf, Ty.variantAlternatives?, Ty.packToList_pack]

/-- For a non-empty pack, `variant-or-empty` is the `variant` of the decayed,
duplicate-free pack. -/
theorem variantOrEmpty_of_ne_nil (ts : List Ty) (h : ts ≠ []) :
    variantOrEmpty ts = Ty.variantOf (dedup (ts.map Ty.decay)) := by
  simp [variantOrEmpty, h]

/-- The type-list pack of an empty list is `tuple<>`. -/
@[simp] theorem typeListOf_nil : typeListOf [] = .tuple .packNil := rfl

/-- `META-APPLY(T, As...)` applied to every pack of a list ([exec.cmplsig]/8):
each pack is applied to the template `T`; `none` if any application is
ill-formed (e.g. a non-variadic template such as `type_identity_t` with a
pack of the wrong size). -/
def mapPacks (T : List Ty → Option Ty) : List (List Ty) → Option (List Ty)
  | [] => some []
  | xs :: rest => (T xs).bind fun t => (mapPacks T rest).map (t :: ·)

theorem mapPacks_some (g : List Ty → Ty) (l : List (List Ty)) :
    mapPacks (fun xs => some (g xs)) l = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons xs rest ih =>
    simp only [mapPacks, Option.bind_some, ih, Option.map_some]
    rfl

theorem mapPacks_congr_some {T : List Ty → Option Ty} {g : List Ty → Ty} {l : List (List Ty)}
    (h : ∀ xs ∈ l, T xs = some (g xs)) : mapPacks T l = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons xs rest ih =>
    simp only [mapPacks, h xs (List.mem_cons_self), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rfl

/-- [exec.cmplsig]/7: given two variadic templates `Tuple` and `Variant`,
`gather-signatures<Tag, Completions, Tuple, Variant>` is
`Variant<Tuple<Ts₀...>, Tuple<Ts₁...>, ...>` where `Tsₙ` are the argument
types of the n-th signature in `Completions` whose return type is `Tag`.
`META-APPLY(T, As...)` is `T<As...>` ([exec.cmplsig]/8); it is an Option
because a non-variadic template such as `type_identity_t` may be ill-formed
for the pack. -/
def gatherSignatures (tag : CompletionTag) (cs : CompletionSignatures)
    (tuple : List Ty → Option Ty) (variant : List Ty → Option Ty) : Option Ty :=
  let argLists := (cs.sigs.filter fun s => s.tag == tag).map (·.args)
  (mapPacks tuple argLists).bind variant

/-- [exec.cmplsig]/8: `META-APPLY` applied to a variadic template is the
template applied to the pack. -/
theorem gatherSignatures_variadic (tag : CompletionTag) (cs : CompletionSignatures)
    (tuple : List Ty → Ty) (variant : List Ty → Ty) :
    gatherSignatures tag cs (some ∘ tuple) (some ∘ variant) =
      some (variant (((cs.sigs.filter fun s => s.tag == tag).map (·.args)).map tuple)) := by
  simp only [gatherSignatures, Function.comp_def, mapPacks_some, Option.bind_some]

/-- Only signatures with the given tag contribute to `gather-signatures`. -/
theorem gatherSignatures_filter (tag : CompletionTag) (cs : CompletionSignatures)
    (tuple : List Ty → Option Ty) (variant : List Ty → Option Ty) :
    gatherSignatures tag cs tuple variant =
      gatherSignatures tag ⟨cs.sigs.filter fun s => s.tag == tag⟩ tuple variant := by
  simp only [gatherSignatures, List.filter_filter]
  simp

theorem gatherSignatures_typeList (tag : CompletionTag) (cs : CompletionSignatures) :
    gatherSignatures tag cs (some ∘ typeListOf) (some ∘ typeListOf) =
      some (typeListOf ((cs.sigs.filter fun s => s.tag == tag).map (fun s => typeListOf s.args))) := by
  simp only [gatherSignatures, Function.comp_def, mapPacks_some, Option.bind_some, List.map_map]

/-! ## `value_types_of_t`, `error_types_of_t`, `sends_stopped` -/

/-- [exec.cmplsig]/8: `value_types_of_t<Sndr, Env, Tuple = decayed-tuple,
Variant = variant-or-empty>` for a sender whose completion signatures in `Env`
are `cs`. -/
def valueTypesOf (cs : CompletionSignatures) : Ty :=
  (gatherSignatures .setValue cs (some ∘ decayedTuple) (some ∘ variantOrEmpty)).getD .void

/-- [exec.cmplsig]/8: `error_types_of_t<Sndr, Env, Variant = variant-or-empty>`. -/
def errorTypesOf (cs : CompletionSignatures) : Ty :=
  (gatherSignatures .setError cs typeIdentityOf (some ∘ variantOrEmpty)).getD .void

/-- Comparing `type-list<>` with `type-list<l...>` tests `l` for emptiness. -/
theorem typeListOf_nil_eq {l : List Ty} : (typeListOf [] == typeListOf l) = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs => rfl

/-- [exec.cmplsig]/8: `sends_stopped<Sndr, Env>` is
`!same_as<type-list<>, gather-signatures<set_stopped_t, CS, type-list, type-list>>`
for the sender's completion signatures `CS`. -/
def sendsStopped (cs : CompletionSignatures) : Bool :=
  !(typeListOf [] ==
    (gatherSignatures .setStopped cs (some ∘ typeListOf) (some ∘ typeListOf)).getD (.void))

/-- `sends_stopped` is true exactly when some completion signature is `set_stopped_t()`. -/
@[simp] theorem sendsStopped_iff (cs : CompletionSignatures) :
    sendsStopped cs = true ↔ cs.sigs.any fun s => s.tag == .setStopped := by
  rw [sendsStopped, gatherSignatures_typeList]
  simp only [Option.getD_some, typeListOf_nil_eq, Bool.not_eq_true']
  rw [List.isEmpty_eq_false_iff_exists_mem, List.any_eq_true]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, _, ha, _⟩
    exact ⟨_, (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, _, List.mem_filter.mpr ⟨hs, hst⟩, rfl⟩

/-- A sender sends no stopped completion iff none of its signatures has tag `set_stopped_t()`. -/
theorem sendsStopped_false_iff (cs : CompletionSignatures) :
    sendsStopped cs = false ↔ ∀ s ∈ cs.sigs, s.tag ≠ .setStopped := by
  constructor
  · intro h s hs hst
    have hany : sendsStopped cs = true :=
      Iff.mpr (sendsStopped_iff cs) (List.any_eq_true.mpr ⟨s, hs, by simpa using hst⟩)
    rw [h] at hany
    exact Bool.noConfusion hany
  · intro h
    cases hb : sendsStopped cs with
    | false => rfl
    | true =>
        obtain ⟨s, hs, hst⟩ := List.any_eq_true.mp (Iff.mp (sendsStopped_iff cs) hb)
        simp only [beq_iff_eq] at hst
        exact (h s hs hst).elim

/-- A sender without `set_stopped_t` completion signature does not send stopped. -/
example : sendsStopped ⟨[⟨.setValue, [.int]⟩]⟩ = false := by decide

/-- [exec.cmplsig]/8: with the draft's `Variant`/`Tuple` arguments,
`value_types_of_t` is the `variant-or-empty` of `decayed-tuple<Ts...>` over the
value signatures. -/
theorem valueTypesOf_eq (cs : CompletionSignatures) :
    valueTypesOf cs = variantOrEmpty (((cs.sigs.filter fun s => s.tag == .setValue).map (·.args)).map decayedTuple) := by
  simp only [valueTypesOf, gatherSignatures, Function.comp_def, mapPacks_some, Option.bind_some,
    Option.getD_some, List.map_map]

/-- The single element of a pack, `void` if the pack is not a singleton. -/
def errTypeOfList : List Ty → Ty
  | [t] => t
  | _ => .void


/-- [exec.cmplsig]/8: `error_types_of_t` is the `variant-or-empty` of the error
types; `type_identity_t` is well-formed because every `set_error_t(Err)` has
one argument. -/
theorem errorTypesOf_eq (cs : CompletionSignatures)
    (h : ∀ s ∈ cs.sigs, s.tag = .setError → s.args.length = 1) :
    errorTypesOf cs =
      variantOrEmpty ((cs.sigs.filter fun s => s.tag == .setError).map (fun s => errTypeOfList s.args)) := by
  simp only [errorTypesOf, gatherSignatures]
  have h' : mapPacks typeIdentityOf ((cs.sigs.filter fun s => s.tag == .setError).map (·.args))
      = some ((cs.sigs.filter fun s => s.tag == .setError).map (fun s => errTypeOfList s.args)) := by
    rw [mapPacks_congr_some (g := errTypeOfList)]
    · simp only [List.map_map, Function.comp_def]
    · intro xs hxs
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hxs
      obtain ⟨hm, ht⟩ := List.mem_filter.mp hs
      have hl := h s hm (by simpa using ht)
      match s.args, hl with
      | [a], _ => rfl
  rw [h']
  simp

/-! ## `single-sender-value-type` ([exec.snd.general]) and `decay-copyable-result-datums` ([exec.snd.expos]) -/

/-- The argument packs of the `set_value_t` signatures. -/
def valueArgLists (cs : CompletionSignatures) : List (List Ty) :=
  (cs.sigs.filter fun s => s.tag == .setValue).map (·.args)

/-- The value type produced by one value signature: `decay_t<T>` for
`set_value_t(T)`, `void` for `set_value_t()`, `decayed-tuple<Ts...>` for
`set_value_t(Ts...)` with several types. -/
def singleValueTypeOf : List Ty → Ty
  | [] => .void
  | [t] => Ty.decay t
  | ts => decayedTuple ts

/-- [exec.snd.general]: `single-sender-value-type<Sndr, Env>`: the type `V` of
the single value a single-value sender produces, or `none` if ill-formed.
It is `decay_t<T>` if the sender has one `set_value_t(T)` signature, `void`
if it has only `set_value_t()` (or no value signature), the `decayed-tuple`
of the arguments if it has one signature with several arguments, and
ill-formed otherwise. -/
def singleSenderValueType (cs : CompletionSignatures) : Option Ty :=
  let l := valueArgLists cs
  if l.length = 1 then l.head?.map singleValueTypeOf
  else if l.isEmpty then some .void
  else none

/-- `single-sender-value-type` is ill-formed iff the sender has more than one
value completion signature. -/
theorem singleSenderValueType_eq_none_iff (cs : CompletionSignatures) :
    singleSenderValueType cs = none ↔ 1 < (valueArgLists cs).length := by
  unfold singleSenderValueType
  cases h : valueArgLists cs with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil =>
      cases a with
      | nil => simp
      | cons t ts => cases ts with
        | nil => simp
        | cons u us => simp
    | cons b rest2 => simp

/-- A sender with value signatures `set_value_t(int)` has single value type `int`. -/
example : singleSenderValueType ⟨[⟨.setValue, [.int]⟩, ⟨.setStopped, []⟩]⟩ = some .int := by decide

/-- A sender with value signature `set_value_t(int, float)` has single value type `tuple<int, float>`. -/
example : singleSenderValueType ⟨[⟨.setValue, [.int, .float]⟩]⟩ = some (.tuple (.pack [.int, .float])) := by
  decide

/-- A sender with value signature `set_value_t()` has single value type `void`. -/
example : singleSenderValueType ⟨[⟨.setValue, []⟩]⟩ = some .void := by decide

/-- A sender with value signatures `set_value_t(int)` and `set_value_t(float)` has no single value type. -/
example : singleSenderValueType ⟨[⟨.setValue, [.int]⟩, ⟨.setValue, [.float]⟩]⟩ = none := by decide

/-- [exec.snd.expos]: `decay-copyable-result-datums(cs)` throws unless every
argument type `Ts` of every signature satisfies
`is_constructible_v<decay_t<Ts>, Ts>`; `constructible a b` models
`is_constructible_v<a, b>`. Here the result is `true` when it does not throw. -/
def decayCopyableResultDatums (constructible : Ty → Ty → Bool) (cs : CompletionSignatures) : Bool :=
  cs.sigs.all fun s => s.args.all fun t => constructible (Ty.decay t) t

/-- The trait `is_constructible_v<decay_t<T>, T>` holds whenever the target type
is the decay of the source: `constructible a b` is true whenever `a` is the
decay of `b`. -/
theorem decayCopyableResultDatums_of_decay {constructible : Ty → Ty → Bool}
    (h : ∀ t, constructible (Ty.decay t) t = true) (cs : CompletionSignatures) :
    decayCopyableResultDatums constructible cs = true := by
  simp only [decayCopyableResultDatums, List.all_eq_true]
  exact fun s _ t _ => h t

/-- The canonical reading: `is_constructible_v<decay_t<T>, T>` is true for the
type `T` whose decayed type is constructible from `T`; modelled as `a == decay b`.
This satisfies `decay-copyable-result-datums` for every sender. -/
theorem decayCopyableResultDatums_canonical (cs : CompletionSignatures) :
    decayCopyableResultDatums (fun a b => a == Ty.decay b) cs = true :=
  decayCopyableResultDatums_of_decay (fun t => by simp) cs

/-- A trait under which no argument type is constructible makes
`decay-copyable-result-datums` throw for every sender that completes with
arguments. -/
theorem decayCopyableResultDatums_false {cs : CompletionSignatures}
    (h : ∃ s ∈ cs.sigs, ∃ t ∈ s.args, True) :
    decayCopyableResultDatums (fun _ _ => false) cs = false := by
  obtain ⟨s, hs, t, ht, _⟩ := h
  simp only [decayCopyableResultDatums, List.all_eq_false]
  refine ⟨s, hs, fun h => ?_⟩
  rw [List.all_eq_false.mpr ⟨t, ht, fun h => Bool.noConfusion h⟩] at h
  exact Bool.noConfusion h

/-! ## The example of [exec.cmplsig]/2 -/

/-- The `completion_signatures` member of `my_sender` in the example of
[exec.cmplsig]/2. -/
def mySenderSigs : CompletionSignatures :=
  ⟨[⟨.setValue, []⟩, ⟨.setValue, [.int, .float]⟩, ⟨.setError, [.exceptionPtr]⟩,
    ⟨.setError, [.errorCode]⟩, ⟨.setStopped, []⟩]⟩

/-- The sender can complete by calling `set_value(rcvr)` or `set_value(rcvr, int, float)`. -/
example : mySenderSigs.countOf .setValue = 2 := by decide

/-- It can complete by `set_error(rcvr, exception_ptr)` or `set_error(rcvr, error_code)`. -/
example : mySenderSigs.countOf .setError = 2 := by decide

/-- It can complete by `set_stopped(rcvr)`, so it sends stopped. -/
example : sendsStopped mySenderSigs = true := by decide

/-- All five signatures are completion signatures. -/
example : mySenderSigs.sigs.all (fun s => isCompletionSignature s.toFnType) = true := by
  decide

/-- `value_types_of_t<my_sender>` is `variant<tuple<>, tuple<int, float>>`. -/
example : valueTypesOf mySenderSigs = .variantOf [.tuple .packNil, .tuple (.pack [.int, .float])] := by
  decide

/-- `error_types_of_t<my_sender>` is `variant<exception_ptr, error_code>`. -/
example : errorTypesOf mySenderSigs = .variantOf [.exceptionPtr, .errorCode] := by
  refine errorTypesOf_eq _ ?_
  decide

/-- `my_sender` is not a single-value sender. -/
example : singleSenderValueType mySenderSigs = none := by decide

/-! ## Completion operations -/

/-- A completion operation `set(rcvr, args...)` together with its arguments,
typed by a signature ([exec.async.ops]/3). -/
structure Completion where
  /-- The completion signature the operation matches. -/
  sig : CompletionSignature
  /-- The arguments `args...`, each of the type named by the signature. -/
  args : ArgList (.pack sig.args)

/-- Build an argument list from type/value pairs. -/
def ArgList.ofList : (l : List ((t : Ty) × Val t)) → ArgList (.pack (l.map Sigma.fst))
  | [] => .nil
  | ⟨_, v⟩ :: rest => .cons v (ArgList.ofList rest)

/-- A `set_value_t` completion whose arguments are given by a list of
type/value pairs. -/
def Completion.ofArgs (l : List ((t : Ty) × Val t)) : Completion :=
  match l with
  | [] => ⟨⟨.setValue, []⟩, .nil⟩
  | _ :: _ => ⟨⟨.setValue, l.map Sigma.fst⟩, ArgList.ofList l⟩

/-- The typed arguments of a completion, as a list of type/value pairs. -/
def Completion.toList : (args : List Ty) → ArgList (.pack args) → List ((t : Ty) × Val t)
  | [], .nil => []
  | _ :: _, .cons v rest => ⟨_, v⟩ :: toList _ rest

/-- The arguments' types are the signature's argument types. -/
theorem Completion.toList_types (args : List Ty) (a : ArgList (.pack args)) :
    (Completion.toList args a).map Sigma.fst = args := by
  induction args with
  | nil => cases a; rfl
  | cons t ts ih =>
    cases a with
    | cons v rest => simp [Completion.toList, ih rest]

/-- An engaged `optional<V>` holding the arguments of a `set_value_t` completion
as its value, `V` being the single value type of the signature
([exec.stopped.opt]/4). A `set_value_t()` completion has no such value: the
adaptor's `check-types` rejects it ([exec.stopped.opt]/3). -/
def Completion.toOptional (c : Completion) : OptVal (singleValueTypeOf c.sig.args) :=
  match c.sig, c.args with
  | ⟨_, [_]⟩, .cons v .nil => .some (Val.decayVal _ v)
  | ⟨_, t1 :: t2 :: ts⟩, args =>
    .some (.tupleVal (cast (congrArg ArgList (Ty.packMap_pack Ty.decay (t1 :: t2 :: ts))) (Val.decayArgs args)))
  | ⟨_, []⟩, .nil => .none

end CppStd.Exec.Part03
