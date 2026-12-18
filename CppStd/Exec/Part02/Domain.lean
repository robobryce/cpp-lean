import CppStd.Exec.Part02.Awaitable

/-!
# Execution domains and sender transformation

[exec.domain.indeterminate] `execution::indeterminate_domain`,
[exec.domain.default] `execution::default_domain`,
[exec.snd.transform] `execution::transform_sender`,
[exec.snd.apply] `execution::apply_sender`.

A domain is a class type with static member `transform_sender` and
`apply_sender`. Domains are represented by their types; the well-formedness
of a program-defined domain's members is a `TypeInfo` parameter, while the
behaviour of `default_domain` and of `indeterminate_domain` is defined here
as the draft defines it. A well-formed expression is reported with its
type and whether it is `noexcept`.
-/

namespace CppStd.Exec.Part02

/-! ## Domain types -/

/-- [exec.snd.concepts]/6: `tag_of_t<Sndr>` is `decltype(auto(tag))` if
`auto&& [tag, data, ...children] = sndr` would be well-formed, i.e. `tag` is
the first element of a library sender's `product-type` or is obtained by the
tuple-like protocol; otherwise ill-formed. -/
def tagOf (ti : TypeInfo) : Ty → Option Ty
  | .productType tag _ _ => some tag
  | S => ti.tupleLikeTag S

/-- Entity id naming `std::execution::default_domain`. -/
def defaultDomainId : EntityId := ⟨2⟩

/-- The type `std::execution::default_domain` ([exec.domain.default]/1). -/
def defaultDomainTy : Ty := .tpl defaultDomainId .nil

/-- Entity id naming `std::execution::indeterminate_domain`. -/
def indeterminateDomainId : EntityId := ⟨3⟩

/-- The type `indeterminate_domain<Domains...>`
([exec.domain.indeterminate]/1). Its default constructor and its converting
constructor from any object make a value of the type freely obtainable. -/
def indeterminateDomainTy (ds : List Ty) : Ty := .tpl indeterminateDomainId (.ofList ds)

/-- The `Domains...` of a specialization of `indeterminate_domain`. -/
def indeterminateDomainArgs : Ty → Option (List Ty)
  | .tpl n args => if n = indeterminateDomainId then some args.toList else none
  | _ => none

theorem indeterminateDomainArgs_indeterminate (ds : List Ty) :
    indeterminateDomainArgs (indeterminateDomainTy ds) = some ds := by
  simp [indeterminateDomainTy, indeterminateDomainArgs, TyList.toList_ofList]

/-- Whether a type is `default_domain`. -/
def isDefaultDomain : Ty → Bool
  | .tpl n .nil => n == defaultDomainId
  | _ => false

/-- The result of a well-formed expression: its type and its exception
specification. -/
abbrev WFResult := Ty × Bool

/-- `default_domain::transform_sender(Tag(), sndr, envTy)`
([exec.domain.default]/1–3): let `e` be
`tag_of_t<Sndr>().transform_sender(Tag(), sndr, envTy)` if well-formed,
otherwise `static_cast<Sndr>(sndr)`; returns `e`; the exception specification
is `noexcept(e)`. Always well-formed. -/
def defaultDomainTransformSender (ti : TypeInfo) (tag : TransformTag) (S envTy : Ty) : WFResult :=
  match tagOf ti S with
  | some t =>
    match ti.tagTransformSenderWF t tag S envTy with
    | some r => r
    | none => (ti.decayTy S, true)
  | none => (ti.decayTy S, true)

/-- `default_domain::apply_sender(Tag(), sndr, args...)`
([exec.domain.default]/4–7): let `e` be
`Tag().apply_sender(std::forward<Sndr>(sndr), std::forward<Args>(args)...)`;
constraints: `e` is well-formed; returns `e`; the exception specification is
`noexcept(e)`. -/
def defaultDomainApplySender (ti : TypeInfo) (tag S : Ty) (args : List Ty) : Option WFResult :=
  ti.tagApplySenderWF tag S args

/-! ## [exec.domain.indeterminate] `execution::indeterminate_domain` -/

/-- [exec.domain.indeterminate]/2 Mandates: for each `D` in `Domains...`,
`D().transform_sender(Tag(), sndr, envTy)` is ill-formed or has the same
decayed type as `default_domain().transform_sender(...)`. -/
def indeterminateDomainMandates (ti : TypeInfo) (ds : List Ty) (tag : TransformTag)
    (S envTy : Ty) : Prop :=
  ∀ D ∈ ds,
    (ti.userTransformSenderWF D tag S envTy).isNone ∨
      (ti.userTransformSenderWF D tag S envTy).map (fun r => ti.decayTy r.1) =
        some (ti.decayTy (defaultDomainTransformSender ti tag S envTy).1)

/-- [exec.domain.indeterminate]/3 Returns: `indeterminate_domain<Domains...>
::transform_sender(Tag, sndr, envTy)` returns
`default_domain().transform_sender(Tag(), sndr, envTy)`. -/
def indeterminateDomainTransformSender (ti : TypeInfo) (_ds : List Ty) (tag : TransformTag)
    (S envTy : Ty) : WFResult :=
  defaultDomainTransformSender ti tag S envTy

/-- [exec.domain.indeterminate]/4 Remarks: `common_type_t` of two
`indeterminate_domain` specializations is the specialization over the union of
their packs with duplicates removed. -/
def commonDomainType (a b : Ty) : Option Ty :=
  match indeterminateDomainArgs a, indeterminateDomainArgs b with
  | some ds, some ds' => some (indeterminateDomainTy ((ds ++ ds').eraseDups))
  | some ds, none => if ds.isEmpty then some b else some (indeterminateDomainTy (ds ++ [b]))
  | none, some ds' => if ds'.isEmpty then some a else some (indeterminateDomainTy (ds' ++ [a]))
  | none, none => none

theorem commonDomainType_indeterminate (ds ds' : List Ty) :
    commonDomainType (indeterminateDomainTy ds) (indeterminateDomainTy ds') =
      some (indeterminateDomainTy ((ds ++ ds').eraseDups)) := by
  simp [commonDomainType, indeterminateDomainArgs_indeterminate]

theorem commonDomainType_empty (D : Ty) (hD : indeterminateDomainArgs D = none) :
    commonDomainType (indeterminateDomainTy []) D = some D := by
  simp [commonDomainType, indeterminateDomainArgs_indeterminate, hD]

theorem commonDomainType_nonempty (ds : List Ty) (D : Ty) (h : ds ≠ [])
    (hD : indeterminateDomainArgs D = none) :
    commonDomainType (indeterminateDomainTy ds) D =
      some (indeterminateDomainTy (ds ++ [D])) := by
  simp [commonDomainType, indeterminateDomainArgs_indeterminate, h, hD]

/-- Every `D` in either pack is in the common type's pack ([exec.domain.indeterminate]/4). -/
theorem mem_commonDomainType (ds ds' : List Ty) (D : Ty)
    (h : D ∈ ds ∨ D ∈ ds') :
    D ∈ ((ds ++ ds').eraseDups) :=
  List.mem_eraseDups.mpr (List.mem_append.mpr h)

/-! ## [exec.snd.transform] `execution::transform_sender` -/

variable (ti : TypeInfo)

/-- [exec.snd.transform]/1: `start-domain` is `D()` where `D` is the decayed
type of `get_domain(envTy)` if well-formed, and `default_domain` otherwise. -/
def startDomain (envTy : Ty) : Ty :=
  (ti.getDomain envTy).getD defaultDomainTy

/-- [exec.snd.transform]/1: `completion-domain(s)` is `D()` where `D` is the
decayed type of `get_completion_domain<>(get_env(s), envTy)` if well-formed;
otherwise `default_domain`. -/
def completionDomain (s envTy : Ty) : Ty :=
  (ti.getCompletionDomain (ti.senderEnvOf s) envTy).getD defaultDomainTy

/-- `D().transform_sender(tag, s, envTy)` for any domain type `D`: the
draft-defined behaviour for `default_domain` and `indeterminate_domain`, the
program-defined behaviour otherwise. -/
def domainTransformSender (dom : Ty) (tag : TransformTag) (s envTy : Ty) : Option WFResult :=
  if isDefaultDomain dom then some (defaultDomainTransformSender ti tag s envTy)
  else match indeterminateDomainArgs dom with
    | some ds => some (indeterminateDomainTransformSender ti ds tag s envTy)
    | none => ti.userTransformSenderWF dom tag s envTy

/-- [exec.snd.transform]/2: `transformed-sndr(dom, tag, s)` is
`dom.transform_sender(tag, s, envTy)` if well-formed, otherwise
`default_domain().transform_sender(tag, s, envTy)`. -/
def transformedSndr (dom : Ty) (tag : TransformTag) (s envTy : Ty) : WFResult :=
  (domainTransformSender ti dom tag s envTy).getD (defaultDomainTransformSender ti tag s envTy)

/-- [exec.snd.transform]/2: `transform-recurse(dom, tag, s)` is
`transformed-sndr(dom, tag, s)` if that and `s` have the same type ignoring
cv-qualifiers; otherwise it is `transform-recurse(dom2, tag, s2)` where `s2`
is `transformed-sndr(dom, tag, s)` and `dom2` is `start-domain` if `tag` is
`start`, `completion-domain(s2)` otherwise. The draft's recursion is on the
successively transformed sender; `fuel` bounds it, and at zero fuel the
transformed sender is returned. The Boolean component is `noexcept` of the
whole expression: every `transform_sender` call in the chain is evaluated. -/
def transformRecurse : Nat → Ty → TransformTag → Ty → Ty → WFResult
  | 0, dom, tag, s, envTy => transformedSndr ti dom tag s envTy
  | fuel + 1, dom, tag, s, envTy =>
    let r := transformedSndr ti dom tag s envTy
    if sameIgnoringCV r.1 s then r
    else
      let dom2 := if tag == .start then startDomain ti envTy else completionDomain ti r.1 envTy
      let rest := transformRecurse fuel dom2 tag r.1 envTy
      (rest.1, r.2 && rest.2)

/-- [exec.snd.transform]/2–4: `tmp-sndr` is
`transform-recurse(completion-domain(sndr), set_value, sndr)`. -/
def tmpSndr (fuel : Nat) (sndr envTy : Ty) : WFResult :=
  transformRecurse ti fuel (completionDomain ti sndr envTy) .setValue sndr envTy

/-- [exec.snd.transform]/2–4: `final-sndr` is
`transform-recurse(start-domain, start, tmp-sndr)`; `transform_sender(sndr,
envTy)` returns it, and its exception specification is
`noexcept(final-sndr)`. -/
def transformSender (fuel : Nat) (sndr envTy : Ty) : WFResult :=
  let t := tmpSndr ti (fuel / 2) sndr envTy
  transformRecurse ti (fuel - fuel / 2) (startDomain ti envTy) .start t.1 envTy

theorem transformSender_noexcept (fuel : Nat) (sndr envTy : Ty) :
    (transformSender ti fuel sndr envTy).2 = true ↔
      (transformRecurse ti (fuel - fuel / 2) (startDomain ti envTy) .start
        (tmpSndr ti (fuel / 2) sndr envTy).1 envTy).2 = true := by
  simp [transformSender]

/-- If the first transformation already yields the sender's own type, no
further transformation happens ([exec.snd.transform]/2). -/
theorem transformRecurse_fixed_point (dom : Ty) (tag : TransformTag) (s envTy : Ty)
    (h : sameIgnoringCV (transformedSndr ti dom tag s envTy).1 s) (fuel : Nat) :
    transformRecurse ti (fuel + 1) dom tag s envTy = transformedSndr ti dom tag s envTy := by
  simp only [transformRecurse, h]
  simp

/-! ## [exec.snd.apply] `execution::apply_sender` -/

/-- [exec.snd.apply]/1–4: let `e` be
`dom.apply_sender(Tag(), sndr, args...)` if well-formed, otherwise
`default_domain().apply_sender(...)`; constraints: `e` is well-formed;
returns `e`; the exception specification is `noexcept(e)`. -/
def applySender (dom tag S : Ty) (args : List Ty) : Option WFResult :=
  if isDefaultDomain dom then defaultDomainApplySender ti tag S args
  else (ti.userApplySenderWF dom tag S args).orElse (fun _ => defaultDomainApplySender ti tag S args)

theorem applySender_default (tag S : Ty) (args : List Ty) :
    applySender ti defaultDomainTy tag S args = defaultDomainApplySender ti tag S args := by
  simp [applySender, isDefaultDomain, defaultDomainTy, defaultDomainId]


theorem applySender_fallback (dom tag S : Ty) (args : List Ty)
    (h : (ti.userApplySenderWF dom tag S args).isNone) (hd : ¬ isDefaultDomain dom) :
    applySender ti dom tag S args = defaultDomainApplySender ti tag S args := by
  rw [applySender]
  simp only [hd, Option.orElse]
  cases h' : ti.userApplySenderWF dom tag S args with
  | none => rfl
  | some _ => rw [h'] at h; exact absurd h (by simp)

end CppStd.Exec.Part02
