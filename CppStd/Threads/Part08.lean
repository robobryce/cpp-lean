import CppStd.Core
import CppStd.Threads.Part08.Exec
import CppStd.Threads.Part08.Protectable
import CppStd.Threads.Part08.Rcu
import CppStd.Threads.Part08.RcuBase
import CppStd.Threads.Part08.RcuDomain
import CppStd.Threads.Part08.Hp
import CppStd.Threads.Part08.SafereclGeneral
import CppStd.Threads.Part08.HpHolderRef

/-!
# [saferecl] Safe reclamation

Unit threads-08: [saferecl.general], [saferecl.rcu] (rcu-protectable types,
regions of RCU protection, `<rcu>` synopsis, `rcu_obj_base<T, D>`,
`rcu_domain` and its non-member functions) and [saferecl.hp] (hazard
pointers, protection epochs, possibly-reclaimable objects, `<hazard_pointer>`
synopsis, `hazard_pointer_obj_base<T, D>`, `hazard_pointer` and its non-member
functions).

The helper modules hold the formalization:

* `CppStd.Threads.Part08.Exec` — the execution model (happens before, strongly
  happens before, potentially concurrent, data race);
* `CppStd.Threads.Part08.Protectable` — rcu-protectable and hazard-protectable
  class types ([saferecl.rcu.general]/2, [saferecl.hp.general]/2);
* `CppStd.Threads.Part08.Rcu` — lock/unlock traces, regions of RCU protection and
  the protection guarantee ([saferecl.rcu.general]/3–/6);
* `CppStd.Threads.Part08.RcuBase` — `rcu_obj_base<T, D>` ([saferecl.rcu.base]);
* `CppStd.Threads.Part08.RcuDomain` — `rcu_domain` and the `<rcu>` non-member
  functions ([saferecl.rcu.domain]);
* `CppStd.Threads.Part08.Hp` — hazard pointers ([saferecl.hp.general]),
  `<hazard_pointer>` synopsis, `hazard_pointer_obj_base<T, D>`
  ([saferecl.hp.base]) and `hazard_pointer` ([saferecl.hp.holder]);
* `CppStd.Threads.Part08.SafereclGeneral` — the contents of the subclause and
  access-deletion races ([saferecl.general]/1) and RCU as a synchronization
  mechanism without mutual exclusion ([saferecl.rcu.general]/1);
* `CppStd.Threads.Part08.HpHolderRef` — object identity for `hazard_pointer`
  objects and the `*this` returned by `operator=` ([saferecl.hp.holder.ctor]/6).

This module ties them together into one model of safe reclamation.
-/

namespace CppStd.Threads.Part08

/-! ## [saferecl.general] General -/

/-- [saferecl.general]/1: the subclause relies on the execution model of
[intro.execution] and [intro.races]: evaluations, sequenced before,
happens before, strongly happens before and modification order, as provided
by `Execution`. -/
abbrev SafereclExecution := Execution

/-- [saferecl.general]/1: "an evaluation `A` happens before an evaluation `B`"
and "strongly happens before" in the sense of [intro.races]: the
Bool-valued relations `hb` and `shb` of the execution model, with the
properties of `Execution`. -/
theorem saferecl_general_relations {x : Execution} {a b : Eval} (h : x.sb a b = true) :
    x.hb a b = true ∧ x.shb a b = true :=
  ⟨x.sb_hb _ _ h, x.sb_shb _ _ h⟩

/-- [saferecl.general]/1: the safe-reclamation techniques the subclause
contains, with the header declaring each one. -/
theorem saferecl_contents (t : ReclamationTechnique) :
    t ∈ safereclContents ∧ t.header = (match t with
      | .rcu => "<rcu>" | .hazardPointers => "<hazard_pointer>") := by
  cases t <;> decide

/-! ## [rcu.syn] Header `<rcu>` synopsis -/

/-- [rcu.syn]: the entities declared in namespace `std` by `<rcu>`. -/
inductive RcuHeaderEntity where
  /-- `template<class T, class D = default_delete<T>> class rcu_obj_base;` ([saferecl.rcu.base]). -/
  | rcuObjBase : RcuHeaderEntity
  /-- `class rcu_domain;` ([saferecl.rcu.domain]). -/
  | rcuDomain : RcuHeaderEntity
  /-- `rcu_domain& rcu_default_domain() noexcept;` -/
  | rcuDefaultDomain : RcuHeaderEntity
  /-- `void rcu_synchronize(rcu_domain& dom = rcu_default_domain()) noexcept;` -/
  | rcuSynchronize : RcuHeaderEntity
  /-- `void rcu_barrier(rcu_domain& dom = rcu_default_domain()) noexcept;` -/
  | rcuBarrier : RcuHeaderEntity
  /-- `template<class T, class D = default_delete<T>> void rcu_retire(T* p, D d = D(), rcu_domain& dom = rcu_default_domain());` -/
  | rcuRetire : RcuHeaderEntity
  deriving Repr, DecidableEq

/-- The `<rcu>` synopsis in declaration order. -/
def rcuHeaderSynopsis : List RcuHeaderEntity :=
  [.rcuObjBase, .rcuDomain, .rcuDefaultDomain, .rcuSynchronize, .rcuBarrier, .rcuRetire]

/-- Every entity of the `<rcu>` synopsis is declared exactly once. -/
theorem rcuHeaderSynopsis_nodup : rcuHeaderSynopsis.Nodup := by decide

/-- Every entity of the `<rcu>` synopsis is `noexcept` where the synopsis says
so; the defaulted members and the function specifications are given by
`RcuObjBaseMembers`, `Lockable`, `RcuDomainCopyMembers`, `LockEffect`,
`TryLockSpec`, `UnlockPre`, `UnlockEffect`, `DefaultDomain`,
`RcuSynchronizeSpec`, `RcuBarrierSpec` and `RcuRetireOutcome`. -/
def RcuHeaderEntity.isNoexcept : RcuHeaderEntity → Bool
  | .rcuDefaultDomain => true
  | .rcuSynchronize => true
  | .rcuBarrier => true
  | _ => false

/-! ## The model of safe reclamation -/

/-- [saferecl]: the model of safe reclamation for one program: an execution
with RCU lock/unlock traces, the retirement and reclamation records, and the
obligations that make reclamation safe. -/
structure SafeReclamation extends RcuExecution where
  /-- The evaluation in which each object was retired (by `rcu_retire`,
  `rcu_obj_base::retire` or `hazard_pointer_obj_base::retire`). -/
  retiredIn : Pointer → Option Eval
  /-- The evaluations at which each object was reclaimed (its deleter invoked). -/
  reclaimed : Pointer → List Eval
  /-- The protection epochs of all hazard pointers. -/
  epochs : List ProtectionEpoch
  /-- [saferecl.rcu.general]/5: the protection guarantee of regions of RCU
  protection. -/
  protection : RcuProtection self
  /-- [saferecl.rcu.general]/6: scheduled evaluations are potentially
  concurrent. -/
  scheduled : ScheduledPotentiallyConcurrent self
  /-- [saferecl.hp.general]/6: only possibly-reclaimable objects are reclaimed
  by hazard-pointer retirement. -/
  hpConforming : ConformingReclaimer self retiredIn reclaimed epochs
  /-- [saferecl.hp.general]/4: any given object is retired at most once. -/
  retiredAtMostOnce : ∀ p e₁ e₂, retiredIn p = some e₁ → retiredIn p = some e₂ → e₁ = e₂

/-- The underlying RCU execution. -/
abbrev SafeReclamation.exec (m : SafeReclamation) : RcuExecution := m.toRcuExecution


/-- [saferecl.rcu.general]/5 for an open region: a scheduled evaluation `F`
of a retirement evaluated while the retiring thread is inside a region `R`
of its domain evaluates only after `R` ends. -/
theorem SafeReclamation.open_region_protects (m : SafeReclamation) {t : ThreadId} {d : DomainId}
    {R : Region (m.trace t d)} {E F : Eval} (hs : m.schedules E F = some d)
    (hseq : m.sb (m.regionStart t d R) E = true) :
    m.StronglyHappensBefore (m.regionEnd t d R) F :=
  protection_of_open_region m.exec m.protection hs hseq

/-- [saferecl.hp.general]/6 for hazard pointers: an object protected by an
ongoing epoch that began before its retirement is not reclaimed. -/
theorem SafeReclamation.protected_not_reclaimed (m : SafeReclamation) (X : Pointer)
    (E : ProtectionEpoch) (hE : E ∈ m.epochs) (hassoc : E.assoc = some X) (R : Eval)
    (_hR : m.retiredIn X = some R) (hbegun : m.hb E.start R = true)
    (hopen : ∀ e, E.endedBy e → ∀ A, m.shb e A = false) : ∀ A, A ∉ m.reclaimed X := by
  intro A hA
  exact not_possiblyReclaimable_of_protected (x := m.exec.toExecution) (X := X) E hE hassoc hbegun
    (fun e he => hopen e he A) (m.hpConforming X A R hA)

/-- [saferecl.general]/1: the access-deletion race resolved straightforwardly
by RCU. A reader accesses `X` inside a region `R` of RCU protection that is
open when the updater schedules the deletion `F` of `X`: no access-deletion
race between the access and the deletion. -/
theorem SafeReclamation.open_region_resolves (m : SafeReclamation) {t : ThreadId} {d : DomainId}
    {R : Region (m.trace t d)} {a E F : Eval} (objLoc : Pointer → MemLoc) {X : Pointer}
    (hs : m.schedules E F = some d)
    (hopen : m.sb (m.regionStart t d R) E = true)
    (hinside : m.sb (m.regionStart t d R) a = true ∧ m.sb a (m.regionEnd t d R) = true) :
    ¬ AccessDeletionRace m.toExecution objLoc m.reclaimed X a F :=
  open_region_resolves_access_deletion_race m.exec m.protection objLoc m.reclaimed hs hopen hinside

/-- [saferecl.general]/1: the access-deletion race resolved by hazard pointers.
An object `X` retired while protected by an ongoing epoch `E` is never
reclaimed, so no evaluation (in particular no access sequenced after the start
of `E`) races with the deletion of `X`. -/
theorem SafeReclamation.protected_no_access_deletion_race (m : SafeReclamation)
    (objLoc : Pointer → MemLoc) (X : Pointer) (E : ProtectionEpoch) (hE : E ∈ m.epochs)
    (hassoc : E.assoc = some X) (R : Eval) (hR : m.retiredIn X = some R)
    (hbegun : m.hb E.start R = true)
    (hopen : ∀ e, E.endedBy e → ∀ A, m.shb e A = false) (a d : Eval) :
    ¬ AccessDeletionRace m.toExecution objLoc m.reclaimed X a d :=
  fun hr => (protected_not_reclaimed m X E hE hassoc R hR hbegun hopen d)
    (show d ∈ m.reclaimed X from hr.deletion)


/-- [saferecl.hp.holder.ctor]/6: the reference returned by `operator=` denotes
`*this` after the assignment (`moveAssign_returns_denotes_this`). -/
theorem holder_moveAssign_returns_this (e : Eval) (st : HolderStore) (s : HpState)
    (this other : ObjectId) :
    (moveAssign e st s this other).result = thisRef this :=
  moveAssign_returns_this e st s this other

end CppStd.Threads.Part08
