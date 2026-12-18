import CppStd.Exec.Part02.ScheduleOn

/-!
# The local class `state-type` of `continues_on`

[exec.continues.on]/5 defines a local class `state-type` with the members
`rcvr` (a reference to the outer receiver), `async-result` (of `variant_t`)
and `op-state` (of `operation_t`); /7 remarks that objects of the class can be
used to initialize a structured binding; /9 specifies the `noexcept` clause of
the `get-state` lambda. This file gives the class as data (its members and
their accessibility), the structured-binding rule of [dcl.struct.bind] and the
derivation of the exception specifications from the member initializations.
-/

namespace CppStd.Exec.Part02

open CppStd

/-! ## Structured bindings into a class's members ([dcl.struct.bind]) -/

/-- Accessibility of a class member ([class.access]). -/
inductive MemberAccess where
  | isPublic
  | nonPublic
  deriving Repr, DecidableEq, Inhabited

/-- A member of a class: its type, accessibility and whether it is static. -/
structure ClassMember where
  /-- The declared type of the member. -/
  type : Ty
  /-- Access of the member. -/
  access : MemberAccess
  /-- Whether the member is `static`. -/
  isStatic : Bool
  deriving Repr, DecidableEq

/-- [dcl.struct.bind]/3: a structured binding `auto& [x0, …, xn-1] = e` of a
class type `E` with no base class subobjects names the non-static data
members of `E` in declaration order; it is well-formed iff every non-static
data member of `E` is a direct, public, non-static member (and `E` has no
anonymous union member, which the local classes here never have). Returns the
types the identifiers are bound to. -/
def structuredBinding : List ClassMember → Option (List Ty)
  | ms => if ms.all (fun m => m.access == .isPublic && !m.isStatic) then some (ms.map (·.type)) else none

theorem structuredBinding_allPublic {ms : List ClassMember}
    (h : ∀ m ∈ ms, m.access = .isPublic ∧ m.isStatic = false) :
    structuredBinding ms = some (ms.map (·.type)) := by
  simp only [structuredBinding, List.all_eq_true]
  split
  · rfl
  · rename_i hall
    exfalso
    apply hall
    intro m hm
    obtain ⟨h1, h2⟩ := h m hm
    simp [h1, h2]

/-- A non-public member makes the structured binding ill-formed. -/
theorem structuredBinding_nonPublic {ms : List ClassMember} {m : ClassMember} (hm : m ∈ ms)
    (h : m.access = .nonPublic) : structuredBinding ms = none := by
  simp only [structuredBinding, List.all_eq_true]
  split
  · rename_i hall
    exact absurd (hall m hm) (by simp [h])
  · rfl

/-- [exec.continues.on]/5: the members of the local class `state-type`, in
declaration order: `Rcvr& rcvr`, `variant_t async-result` and
`operation_t op-state`, all public non-static data members of the local
class. -/
def continuesOnStateMembers (rcvrTy variantTy opTy : Ty) : List ClassMember :=
  [{ type := .lref rcvrTy, access := .isPublic, isStatic := false },
   { type := variantTy, access := .isPublic, isStatic := false },
   { type := opTy, access := .isPublic, isStatic := false }]

/-- [exec.continues.on]/7: objects of `state-type` can be used to initialize
a structured binding `auto& [rcvr, async-result, op-state] = state`; the
identifiers name the members in declaration order. -/
theorem structuredBinding_continuesOnState (rcvrTy variantTy opTy : Ty) :
    structuredBinding (continuesOnStateMembers rcvrTy variantTy opTy) =
      some [.lref rcvrTy, variantTy, opTy] := by
  have hall : ∀ m ∈ continuesOnStateMembers rcvrTy variantTy opTy,
      m.access = .isPublic ∧ m.isStatic = false := by
    intro m hm
    simp only [continuesOnStateMembers, List.mem_cons, List.not_mem_nil] at hm
    rcases hm with h | h
    · subst h; simp
    · rcases h with h | h
      · subst h; simp
      · rcases h with h' | h'
        · subst h'; simp
        · exact h'.elim
  rw [structuredBinding_allPublic hall]
  rfl

/-- `operation_t`: `connect_result_t<schedule_result_t<sched_t>, receiver_t>`,
the type of `op-state`. -/
def continuesOnOperationTy (ti : TypeInfo) (sched receiverTy : Ty) : Ty :=
  (ti.connectResult ((ti.scheduleResult sched).getD .void) receiverTy).getD .void


/-! ## Exception specifications ([exec.continues.on]/5, /9) -/

/-- Facts about exception specifications owned by other subclauses:
`noexcept(connect(sndr, rcvr))` ([expr.unary.noexcept]), `noexcept(sch.schedule())`
([exec.sched]), `is_nothrow_constructible_v<T, Args...>` ([meta.unary.prop]). -/
structure NoexceptFacts where
  /-- `noexcept(connect(sndr, rcvr))`. -/
  connectNoexcept : Ty → Ty → Bool
  /-- `noexcept(sch.schedule())` for a scheduler expression of the type. -/
  scheduleNoexcept : Ty → Bool
  /-- `is_nothrow_constructible_v<T, Args...>`. -/
  nothrowConstructible : Ty → List Ty → Bool
  /-- Binding a reference member to an lvalue is not potentially throwing. -/
  bindReferenceNoexcept : Bool

/-- [exec.continues.on]/5: `constexpr bool nothrow = noexcept(connect(schedule(sch),
receiver_t{nullptr}))`: the exception specification of the construction of
`op-state`, hence of the `state-type` constructor, which is declared
`noexcept(nothrow)`. -/
def continuesOnNothrow (ti : TypeInfo) (nf : NoexceptFacts) (sched receiverTy : Ty) : Bool :=
  nf.connectNoexcept ((ti.scheduleResult sched).getD .void) receiverTy

/-- The exception specification of the `state-type` constructor as determined
by the initialization of its three members ([class.except.spec]/1: a
constructor's exception specification is the conjunction of its member
initializations'): the reference member, the variant's default construction
and `connect(schedule(sch), receiver_t{this})`. -/
def continuesOnStateCtorNoexcept (ti : TypeInfo) (nf : NoexceptFacts) (sched receiverTy variantTy : Ty) :
    Bool :=
  nf.bindReferenceNoexcept && nf.nothrowConstructible variantTy [] &&
    nf.connectNoexcept ((ti.scheduleResult sched).getD .void) receiverTy

/-- When binding the reference and default-constructing the `variant_t`
member (its first alternative, `monostate`, is value-initialized) are not
potentially throwing, the constructor's exception specification is `nothrow`,
as the draft states. -/
theorem continuesOnStateCtorNoexcept_eq (ti : TypeInfo) (nf : NoexceptFacts) (sched receiverTy variantTy : Ty)
    (h1 : nf.bindReferenceNoexcept = true) (h2 : nf.nothrowConstructible variantTy [] = true) :
    continuesOnStateCtorNoexcept ti nf sched receiverTy variantTy = continuesOnNothrow ti nf sched receiverTy := by
  simp only [continuesOnStateCtorNoexcept, continuesOnNothrow, h1, h2, Bool.true_and]

/-- [exec.continues.on]/9: the `noexcept` clause of the `get-state` lambda is
`true` iff construction of the returned `state-type` object is not
potentially throwing, i.e. iff `continuesOnNothrow` is `true` (given the
other two member initializations do not throw). -/
theorem continuesOnGetStateNothrow_iff (ti : TypeInfo) (nf : NoexceptFacts) (sched receiverTy variantTy : Ty)
    (h1 : nf.bindReferenceNoexcept = true) (h2 : nf.nothrowConstructible variantTy [] = true) :
    continuesOnGetStateNothrow (continuesOnNothrow ti nf sched receiverTy) = true ↔
      continuesOnStateCtorNoexcept ti nf sched receiverTy variantTy = true := by
  simp only [continuesOnGetStateNothrow]
  rw [continuesOnStateCtorNoexcept_eq ti nf sched receiverTy variantTy h1 h2]


/-- If `connect` of the scheduled operation is potentially throwing, so is
the construction of `state-type`, and the `get-state` lambda's `noexcept`
clause is `false`. -/
theorem continuesOnGetStateNothrow_false (ti : TypeInfo) (nf : NoexceptFacts) (sched receiverTy : Ty)
    (h : nf.connectNoexcept ((ti.scheduleResult sched).getD .void) receiverTy = false) :
    continuesOnGetStateNothrow (continuesOnNothrow ti nf sched receiverTy) = false := by
  simp only [continuesOnGetStateNothrow, continuesOnNothrow, h]

end CppStd.Exec.Part02
