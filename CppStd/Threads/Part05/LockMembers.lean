import CppStd.Threads.Part05.Locks
/-!
# Members of `unique_lock` ([thread.lock.unique.locking]) and `shared_lock`
([thread.lock.shared.locking]) with their error conditions, the timed
members, and move construction/assignment ([thread.lock.unique.cons]/17–19,
[thread.lock.shared.cons]/17–19)

Each locking member of a lock object is "as if by `pm->op()`", where `op` is
the corresponding operation of the mutex. Unlike the mutex operations, a
call in a state that violates its expectation is not undefined behaviour: it
throws `system_error` with the error condition the draft lists
(`operation_not_permitted` if `pm == nullptr`, `resource_deadlock_would_occur`
if on entry `owns` is `true`, `operation_not_permitted` for `unlock()` if on
entry `owns` is `false`).
-/

namespace CppStd.Threads.Part05

/-! ## Delegating members and their error conditions -/

/-- The error situations of the members of `unique_lock` and `shared_lock`
([thread.lock.unique.locking]/4, /10, /16, /22, /26;
[thread.lock.shared.locking]). -/
inductive LockError where
  /-- `pm == nullptr`. -/
  | pmIsNull
  /-- On entry `owns` is `true` (lock, try_lock, try_lock_for, try_lock_until). -/
  | ownsOnEntry
  /-- On entry `owns` is `false` (unlock). -/
  | notOwnsOnEntry
  deriving DecidableEq, Repr

/-- The error condition reported for each error situation. -/
def LockError.errCond : LockError → ErrCond
  | pmIsNull | notOwnsOnEntry => .operationNotPermitted
  | ownsOnEntry => .resourceDeadlockWouldOccur

/-- Table [thread.lock.unique.locking]/4, /10, /16, /22, /26: the error
situations of each member and their error conditions. -/
def lockMemberErrors : List (String × LockError) :=
  [("lock", .pmIsNull), ("lock", .ownsOnEntry),
   ("try_lock", .pmIsNull), ("try_lock", .ownsOnEntry),
   ("try_lock_until", .pmIsNull), ("try_lock_until", .ownsOnEntry),
   ("try_lock_for", .pmIsNull), ("try_lock_for", .ownsOnEntry),
   ("unlock", .pmIsNull), ("unlock", .notOwnsOnEntry)]

/-- The locking members (those with `ownsOnEntry` on entry) are exactly the
four acquiring members. -/
theorem lockMemberErrors_ownsOnEntry {name : String} (h : (name, .ownsOnEntry) ∈ lockMemberErrors) :
    name = "lock" ∨ name = "try_lock" ∨ name = "try_lock_until" ∨ name = "try_lock_for" := by
  simp only [lockMemberErrors, List.mem_cons, List.not_mem_nil, Prod.mk.injEq] at h
  simp_all

/-- Every member lists `pm == nullptr` as an error situation. -/
theorem lockMemberErrors_pmIsNull (name : String) (h : name ∈ lockMemberErrors.map Prod.fst) :
    (name, .pmIsNull) ∈ lockMemberErrors := by
  simp only [lockMemberErrors, List.map_cons, List.mem_cons, List.map_nil,
    List.not_mem_nil] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [lockMemberErrors, h]

/-- The `system_error` thrown for an error situation. -/
def LockError.exception (le : LockError) : Exception := .systemError (some le.errCond)

/-- "As if by `pm->f()`" for a member whose error condition on entry is
`c` when `bad` holds: `pm == nullptr` throws `system_error` with
`operation_not_permitted`; a violating entry state throws `system_error`
with `c` and leaves the object unchanged; otherwise the mutex operation is
applied and, when it returns `r`, `owns` becomes `ownsOf r`
([thread.lock.unique.locking]/1–2, /5–8, /11–14, /17–20, /23–24). -/
def LockObj.member (c : ErrCond) (bad : Bool) (f : σ → Outcome β σ) (ownsOf : β → Bool)
    (s : LockObj σ) : Outcome β (LockObj σ) :=
  match s.mu, bad with
  | none, _ => .throws (LockError.exception .pmIsNull) s
  | some _, true => .throws (.systemError (some c)) s
  | some m, false =>
      match f m with
      | .returns r m' => .returns r ⟨some m', ownsOf r⟩
      | .throws e m' => .throws e ⟨some m', s.owns⟩
      | .blocks => .blocks

/-- The semantics of a delegating member with error conditions: the
specification of `lock`, `try_lock`, `try_lock_for`, `try_lock_until` and
`unlock` of `unique_lock` ([thread.lock.unique.locking]) and of `shared_lock`
([thread.lock.shared.locking]). -/
def MemberOK (c : ErrCond) (bad : Bool) (f : σ → Outcome β σ) (ownsOf : β → Bool)
    (s : LockObj σ) (o : Outcome β (LockObj σ)) : Prop :=
  (s.mu = none ∧ o = .throws (LockError.exception .pmIsNull) s) ∨
  (bad = true ∧ s.mu ≠ none ∧ o = .throws (.systemError (some c)) s) ∨
  (bad = false ∧ ∃ m, s.mu = some m ∧ o =
    match f m with
    | .returns r m' => .returns r ⟨some m', ownsOf r⟩
    | .throws e m' => .throws e ⟨some m', s.owns⟩
    | .blocks => .blocks)

/-- The reference member meets the specification. -/
theorem LockObj.member_ok (c : ErrCond) (bad : Bool) (f : σ → Outcome β σ) (ownsOf : β → Bool)
    (s : LockObj σ) : MemberOK c bad f ownsOf s (s.member c bad f ownsOf) := by
  cases hm : s.mu with
  | none => exact Or.inl ⟨hm, by simp only [member, hm]⟩
  | some m =>
    cases hb : bad with
    | true => exact Or.inr (Or.inl ⟨rfl, hm ▸ by simp, by simp only [member, hm]⟩)
    | false => exact Or.inr (Or.inr ⟨rfl, m, hm, by simp only [member, hm]⟩)

/-- A member called without an associated mutex throws `system_error`
with `operation_not_permitted` and changes nothing ([thread.lock.unique.locking]/4,
/10, /16, /22, /26: "if pm is nullptr"). -/
theorem MemberOK.of_pm_null {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} {o : Outcome β (LockObj σ)} (h : MemberOK c bad f ownsOf s o) (hm : s.mu = none) :
    o = .throws (.systemError (some .operationNotPermitted)) s := by
  rcases h with ⟨hm', ho⟩ | ⟨_, hm', ho⟩ | ⟨_, m, hm', _⟩
  · exact ho
  · exact absurd hm hm'
  · rw [hm] at hm'; simp at hm'

/-- A member called in a violating entry state throws `system_error` with
the listed condition and changes nothing ([thread.lock.unique.locking]/4,
/10, /16, /22, /26: Errors). -/
theorem MemberOK.of_violation {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} {o : Outcome β (LockObj σ)} (h : MemberOK c bad f ownsOf s o)
    (hb : bad = true) (hm : s.mu ≠ none) : o = .throws (.systemError (some c)) s := by
  rcases h with ⟨hm', ho⟩ | ⟨hb', _, ho⟩ | ⟨hb', m, hm', _⟩
  · exact absurd hm' hm
  · exact ho
  · rw [hb] at hb'; exact absurd hb' (by simp)

/-- A member that returns has delegated to the mutex: `owns` is `ownsOf` of
the result and the mutex is still associated ([thread.lock.unique.locking]/2,
/7, /13, /19, /24: Ensures `owns == res`, `owns == true`, `owns == false`). -/
theorem MemberOK.returns {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} {r : β} {s' : LockObj σ} (h : MemberOK c bad f ownsOf s (.returns r s')) :
    bad = false ∧ ∃ m m', s.mu = some m ∧ f m = .returns r m' ∧ s' = ⟨some m', ownsOf r⟩ := by
  rcases h with ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨hb, m, hm, ho⟩
  · simp at ho
  · simp at ho
  · cases hfm : f m with
    | returns r' m' =>
      simp only [hfm] at ho
      injection ho with h1 h2
      subst h2
      subst h1
      exact ⟨hb, m, m', hm, hfm, rfl⟩
    | throws e m' => simp only [hfm] at ho; injection ho
    | blocks => simp only [hfm] at ho; injection ho

/-- A member that blocks has delegated to a mutex operation that blocks. -/
theorem MemberOK.blocks {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} (h : MemberOK c bad f ownsOf s .blocks) :
    bad = false ∧ ∃ m, s.mu = some m ∧ f m = .blocks := by
  rcases h with ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨hb, m, hm, ho⟩
  · simp at ho
  · simp at ho
  · cases hfm : f m with
    | returns r' m' => simp only [hfm] at ho; injection ho
    | throws e m' => simp only [hfm] at ho; injection ho
    | blocks => simp only [hfm] at ho; exact ⟨hb, m, hm, hfm⟩

/-- A member that throws either reports an error condition (no mutex, or a
violating entry state) or propagates the exception of the mutex operation
([thread.lock.unique.locking]/3, /9, /15, /21: Throws: any exception thrown by
`pm->...()`, and `system_error` when an exception is required). -/
theorem MemberOK.throws {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} {e : Exception} {s' : LockObj σ} (h : MemberOK c bad f ownsOf s (.throws e s')) :
    (∃ c', e = .systemError (some c') ∧ s' = s) ∨
    (bad = false ∧ ∃ m m', s.mu = some m ∧ f m = .throws e m' ∧ s' = ⟨some m', s.owns⟩) := by
  rcases h with ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨hb, m, hm, ho⟩
  · injection ho with h1 h2
    subst h1
    subst h2
    exact Or.inl ⟨_, rfl, rfl⟩
  · injection ho with h1 h2
    subst h1
    subst h2
    exact Or.inl ⟨_, rfl, rfl⟩
  · cases hfm : f m with
    | returns r' m' => simp only [hfm] at ho; injection ho
    | throws e' m' =>
      simp only [hfm] at ho
      injection ho with h1 h2
      subst h1
      subst h2
      exact Or.inr ⟨hb, m, m', hm, hfm, rfl⟩
    | blocks => simp only [hfm] at ho; injection ho

/-! ## The locking members of `unique_lock` ([thread.lock.unique.locking]) -/

/-- The five locking members of `unique_lock<Mutex>` over a
\oldconcept{TimedLockable} mutex: `lock`, `try_lock`, `try_lock_until`,
`try_lock_for` and `unlock`, each as a function on the state of the lock
object. The timed members take the absolute/relative time and the time at
which the call starts. -/
structure UniqueLockMembers (σ : Type) (T : TimedLockable σ) where
  /-- `lock()`. -/
  lock : LockObj σ → Outcome Unit (LockObj σ)
  /-- `try_lock()`. -/
  try_lock : LockObj σ → Outcome Bool (LockObj σ)
  /-- `try_lock_until(abs_time)`. -/
  try_lock_until : LockObj σ → TimePoint → Time → Outcome Bool (LockObj σ)
  /-- `try_lock_for(rel_time)`. -/
  try_lock_for : LockObj σ → Duration → Time → Outcome Bool (LockObj σ)
  /-- `unlock()`. -/
  unlock : LockObj σ → Outcome Unit (LockObj σ)

/-- [thread.lock.unique.locking]: every member has the semantics of the
corresponding mutex operation, with the error conditions of /4, /10, /16,
/22 and /26. The `Expects` clauses (/5, /11, /17: the `Mutex` meets the
\oldconcept{TimedLockable} requirements) are the parameter `T`. -/
structure MeetsUniqueLockRequirements (σ : Type) (T : TimedLockable σ)
    (M : UniqueLockMembers σ T) : Prop where
  /-- `lock()` is as if by `pm->lock()`; Ensures `owns == true` when it
  returns. -/
  lock : ∀ s, MemberOK .resourceDeadlockWouldOccur s.owns T.lock (fun _ => true) s (M.lock s)
  /-- `try_lock()` is as if by `pm->try_lock()`; Ensures `owns == res`. -/
  try_lock : ∀ s, MemberOK .resourceDeadlockWouldOccur s.owns T.tryLock id s (M.try_lock s)
  /-- `try_lock_until(abs_time)` is as if by `pm->try_lock_until(abs_time)`. -/
  try_lock_until : ∀ s abs start, MemberOK .resourceDeadlockWouldOccur s.owns
    (fun m => (T.tryLockUntil m abs start).outcome) id s (M.try_lock_until s abs start)
  /-- `try_lock_for(rel_time)` is as if by `pm->try_lock_for(rel_time)`. -/
  try_lock_for : ∀ s rel start, MemberOK .resourceDeadlockWouldOccur s.owns
    (fun m => (T.tryLockFor m rel start).outcome) id s (M.try_lock_for s rel start)
  /-- `unlock()` is as if by `pm->unlock()`; Ensures `owns == false`. -/
  unlock : ∀ s, MemberOK .operationNotPermitted (!s.owns) T.unlock (fun _ => false) s (M.unlock s)

/-- Reference members: each delegates to the mutex operation with the error
conditions of [thread.lock.unique.locking]. -/
def refUniqueLockMembers (T : TimedLockable σ) : UniqueLockMembers σ T where
  lock s := s.member .resourceDeadlockWouldOccur s.owns T.lock (fun _ => true)
  try_lock s := s.member .resourceDeadlockWouldOccur s.owns T.tryLock id
  try_lock_until s abs start :=
    s.member .resourceDeadlockWouldOccur s.owns (fun m => (T.tryLockUntil m abs start).outcome) id
  try_lock_for s rel start :=
    s.member .resourceDeadlockWouldOccur s.owns (fun m => (T.tryLockFor m rel start).outcome) id
  unlock s := s.member .operationNotPermitted (!s.owns) T.unlock (fun _ => false)

/-- The reference members meet the requirements. -/
theorem refUniqueLockMembers_meets (T : TimedLockable σ) :
    MeetsUniqueLockRequirements σ T (refUniqueLockMembers T) :=
  ⟨fun s => LockObj.member_ok _ _ _ _ s, fun s => LockObj.member_ok _ _ _ _ s,
   fun s _ _ => LockObj.member_ok _ _ _ _ s, fun s _ _ => LockObj.member_ok _ _ _ _ s,
   fun s => LockObj.member_ok _ _ _ _ s⟩

/-- On an associated mutex and a non-violating entry state, the member is
exactly the delegated mutex operation. -/
theorem MemberOK.delegate {c : ErrCond} {bad : Bool} {f : σ → Outcome β σ} {ownsOf : β → Bool}
    {s : LockObj σ} {m : σ} {o : Outcome β (LockObj σ)} (h : MemberOK c bad f ownsOf s o)
    (hm : s.mu = some m) (hb : bad = false) : o =
    match f m with
    | .returns r m' => .returns r ⟨some m', ownsOf r⟩
    | .throws e m' => .throws e ⟨some m', s.owns⟩
    | .blocks => .blocks := by
  rcases h with ⟨hm', _⟩ | ⟨hb', _⟩ | ⟨hb', m₀, hm', ho⟩
  · rw [hm'] at hm; exact absurd hm (by simp)
  · rw [hb] at hb'; exact absurd hb' (by simp)
  · rw [hm'] at hm
    have : m₀ = m := by injection hm
    subst this
    exact ho

/-- Consequences of the requirements: on an associated, non-owning lock
object `lock()` returns with ownership exactly when the mutex's `lock()`
returns ([thread.lock.unique.locking]/1–2: Effects "as if by pm->lock()",
Ensures `owns == true`). -/
theorem MeetsUniqueLockRequirements.lock_returns {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) {m m' : σ}
    (hm : T.lock m = .returns () m') : M.lock ⟨some m, false⟩ = .returns () ⟨some m', true⟩ := by
  rw [(h.lock ⟨some m, false⟩).delegate rfl rfl, hm]

/-- `try_lock()` on an associated, non-owning object returns the mutex's
result and sets `owns` to it ([thread.lock.unique.locking]/6–8). -/
theorem MeetsUniqueLockRequirements.try_lock_returns {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) {m m' : σ} {r : Bool}
    (hm : T.tryLock m = .returns r m') : M.try_lock ⟨some m, false⟩ = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock ⟨some m, false⟩).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `try_lock_for(rel_time)` on an associated, non-owning object returns the
mutex's result and sets `owns` to it ([thread.lock.unique.locking]/17–20). -/
theorem MeetsUniqueLockRequirements.try_lock_for_returns {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) {m m' : σ} {r : Bool}
    {rel : Duration} {start finish : Time}
    (hm : T.tryLockFor m rel start = ⟨.returns r m', finish⟩) :
    M.try_lock_for ⟨some m, false⟩ rel start = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock_for ⟨some m, false⟩ rel start).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `try_lock_until(abs_time)` on an associated, non-owning object returns
the mutex's result and sets `owns` to it ([thread.lock.unique.locking]/11–14). -/
theorem MeetsUniqueLockRequirements.try_lock_until_returns {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) {m m' : σ} {r : Bool}
    {abs : TimePoint} {start finish : Time}
    (hm : T.tryLockUntil m abs start = ⟨.returns r m', finish⟩) :
    M.try_lock_until ⟨some m, false⟩ abs start = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock_until ⟨some m, false⟩ abs start).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `unlock()` on an owning object relinquishes ownership when the mutex's
`unlock()` returns ([thread.lock.unique.locking]/23–24). -/
theorem MeetsUniqueLockRequirements.unlock_returns {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) {m m' : σ}
    (hm : T.unlock m = .returns () m') : M.unlock ⟨some m, true⟩ = .returns () ⟨some m', false⟩ := by
  rw [(h.unlock ⟨some m, true⟩).delegate rfl rfl, hm]

/-- `lock()` on an owning object throws `system_error` with
`resource_deadlock_would_occur` ([thread.lock.unique.locking]/4). -/
theorem MeetsUniqueLockRequirements.lock_ownsOnEntry {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) (m : σ) :
    M.lock ⟨some m, true⟩ = .throws (.systemError (some .resourceDeadlockWouldOccur)) ⟨some m, true⟩ :=
  (h.lock ⟨some m, true⟩).of_violation rfl (by simp)

/-- `unlock()` on a non-owning object throws `system_error` with
`operation_not_permitted` ([thread.lock.unique.locking]/26). -/
theorem MeetsUniqueLockRequirements.unlock_notOwnsOnEntry {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) (m : σ) :
    M.unlock ⟨some m, false⟩ =
      .throws (.systemError (some .operationNotPermitted)) ⟨some m, false⟩ :=
  (h.unlock ⟨some m, false⟩).of_violation rfl (by simp)

/-- Every member called on a default-constructed (or released) lock object
throws `system_error` with `operation_not_permitted` ([thread.lock.unique.locking]/4,
/10, /16, /22, /26: "if pm is nullptr"). -/
theorem MeetsUniqueLockRequirements.pm_null {σ : Type} {T : TimedLockable σ}
    {M : UniqueLockMembers σ T} (h : MeetsUniqueLockRequirements σ T M) (s : LockObj σ)
    (hm : s.mu = none) :
    M.lock s = .throws (.systemError (some .operationNotPermitted)) s ∧
    M.try_lock s = .throws (.systemError (some .operationNotPermitted)) s ∧
    M.unlock s = .throws (.systemError (some .operationNotPermitted)) s ∧
    (∀ abs start, M.try_lock_until s abs start = .throws (.systemError (some .operationNotPermitted)) s) ∧
    (∀ rel start, M.try_lock_for s rel start = .throws (.systemError (some .operationNotPermitted)) s) :=
  ⟨(h.lock s).of_pm_null hm, (h.try_lock s).of_pm_null hm, (h.unlock s).of_pm_null hm,
   fun _ _ => (h.try_lock_until s _ _).of_pm_null hm,
   fun _ _ => (h.try_lock_for s _ _).of_pm_null hm⟩

/-- The earlier `uniqueLockOps` model (which yields `none` on a violating
entry state) agrees with the reference members wherever it has requirements. -/
theorem uniqueLockOps_agrees_member {σ : Type} (L : Lockable σ) (m : σ) :
    (uniqueLockOps L).lock ⟨some m, false⟩ = some ((⟨some m, false⟩ : LockObj σ).member
      .resourceDeadlockWouldOccur false L.lock (fun _ => true)) ∧
    (uniqueLockOps L).try_lock ⟨some m, false⟩ = some ((⟨some m, false⟩ : LockObj σ).member
      .resourceDeadlockWouldOccur false L.tryLock id) ∧
    (uniqueLockOps L).unlock ⟨some m, true⟩ = some ((⟨some m, true⟩ : LockObj σ).member
      .operationNotPermitted false L.unlock (fun _ => false)) := by
  unfold uniqueLockOps withMutex LockObj.member
  simp only [Bool.not_false, ite_true, id_eq]
  refine ⟨?_, ?_, ?_⟩
  · cases h : L.lock m with
    | returns v s' => cases v; simp
    | throws e s' => simp
    | blocks => simp
  · cases h : L.tryLock m with
    | returns r s' => simp
    | throws e s' => simp
    | blocks => simp
  · cases h : L.unlock m with
    | returns v s' => cases v; simp
    | throws e s' => simp
    | blocks => simp

/-! ## Move construction and assignment ([thread.lock.unique.cons]/17–19, [thread.lock.shared.cons]/17–19) -/

/-- Move construction `unique_lock(unique_lock&& u) noexcept`: the new
object gets `u`'s state as it was just prior to the construction; `u` is
left with `pm == nullptr` and `owns == false`. The result is the pair
(new object, `u` after the construction). -/
def LockObj.moveFrom (u : LockObj σ) : LockObj σ × LockObj σ := (u, ⟨none, false⟩)

/-- The new object has the source's mutex and ownership
([thread.lock.unique.cons]/17: Ensures `pm == u_p.pm` and `owns == u_p.owns`). -/
theorem LockObj.moveFrom_new (u : LockObj σ) : (u.moveFrom).1 = u := rfl

/-- The source is disassociated and does not own ([thread.lock.unique.cons]/17:
`u.pm == 0` and `u.owns == false`). -/
theorem LockObj.moveFrom_source (u : LockObj σ) : (u.moveFrom).2 = ⟨none, false⟩ := rfl

/-- The destructor of a lock object: if it owns a lock, calls `pm->unlock()`
([thread.lock.unique.cons]/20, [thread.lock.shared.cons]/20). -/
def LockObj.destroy (L : Lockable σ) (s : LockObj σ) : Outcome Unit (LockObj σ) :=
  match s.mu with
  | some m => if s.owns then (L.unlock m).mapState fun m' => ⟨some m', false⟩ else .returns () s
  | none => .returns () s

/-- `x.swap(y)`: exchanges the states of the two lock objects
([thread.lock.unique.mod]/1; the same as `swapLocks` in the root module). -/
def swapLockObjs (x y : LockObj σ) : LockObj σ × LockObj σ := (y, x)

/-- Move assignment `operator=(unique_lock&& u) noexcept`: Equivalent to
`unique_lock(std::move(u)).swap(*this)`; the temporary is destroyed, so
if `*this` owned a lock, `pm->unlock()` is called on the mutex `*this`
held. The result is `(*this, u)` after the assignment. -/
def LockObj.moveAssign (L : Lockable σ) (this u : LockObj σ) : Outcome Unit (LockObj σ × LockObj σ) :=
  let temp := u.moveFrom.1
  let (temp', this') := swapLockObjs temp this
  match temp'.destroy L with
  | .returns _ _ => .returns () (this', u.moveFrom.2)
  | .throws e _ => .throws e (this', u.moveFrom.2)
  | .blocks => .blocks

/-- If `*this` owns no lock, move assignment never calls `unlock()` and
leaves `*this` with `u`'s former state and `u` empty; it returns `*this`
([thread.lock.unique.cons]/18–19). -/
theorem LockObj.moveAssign_notOwns (L : Lockable σ) (m : σ) (u : LockObj σ) :
    (⟨some m, false⟩ : LockObj σ).moveAssign L u = .returns () (u, ⟨none, false⟩) ∧
      (⟨none, false⟩ : LockObj σ).moveAssign L u = .returns () (u, ⟨none, false⟩) := by
  simp only [moveAssign, swapLockObjs, moveFrom, destroy]
  simp

/-- If `*this` owns a lock on `m` and `m.unlock()` returns, move assignment
unlocks `m`, gives `*this` the state of `u` and leaves `u` empty. -/
theorem LockObj.moveAssign_unlocks (L : Lockable σ) (m m' : σ) (u : LockObj σ)
    (h : L.unlock m = .returns () m') :
    (⟨some m, true⟩ : LockObj σ).moveAssign L u = .returns () (u, ⟨none, false⟩) := by
  simp only [moveAssign, swapLockObjs, moveFrom, destroy, ite_true, h]
  rfl

/-- If `*this` owns a lock and the `unlock()` of its mutex throws, the
exception propagates out of the move assignment. -/
theorem LockObj.moveAssign_throws (L : Lockable σ) (m m' : σ) (u : LockObj σ) (e : Exception)
    (h : L.unlock m = .throws e m') :
    (⟨some m, true⟩ : LockObj σ).moveAssign L u = .throws e (u, ⟨none, false⟩) := by
  simp only [moveAssign, swapLockObjs, moveFrom, destroy, ite_true, h]
  rfl

/-- After a move assignment the source is empty and the target holds the
source's former mutex and ownership ([thread.lock.unique.cons]/18). -/
theorem LockObj.moveAssign_target (L : Lockable σ) (this u : LockObj σ)
    (o : Outcome Unit (LockObj σ × LockObj σ)) (h : this.moveAssign L u = o) :
    o = .returns () (u, ⟨none, false⟩) ∨ (∃ e, o = .throws e (u, ⟨none, false⟩)) ∨ o = .blocks := by
  simp only [moveAssign, swapLockObjs, moveFrom] at h
  split at h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨_, h.symm⟩)
  · exact Or.inr (Or.inr h.symm)

/-! ## `shared_lock` ([thread.lock.shared.cons], [thread.lock.shared.locking]) -/

/-- A \oldconcept{SharedTimedLockable} mutex ([thread.req.lockable.shared.timed]): the
three shared operations of \oldconcept{SharedLockable} and the two timed shared
operations, required by the timed constructors and members of `shared_lock`
([thread.lock.shared.cons]/11, /14; [thread.lock.shared.locking]/11, /17). -/
structure SharedTimedLockable (σ : Type) where
  /-- `m.lock_shared()`. -/
  lockShared : σ → Outcome Unit σ
  /-- `m.try_lock_shared()`. -/
  tryLockShared : σ → Outcome Bool σ
  /-- `m.unlock_shared()`. -/
  unlockShared : σ → Outcome Unit σ
  /-- `m.try_lock_shared_for(rel_time)`. -/
  tryLockSharedFor : σ → Duration → Time → TimedOutcome Bool σ
  /-- `m.try_lock_shared_until(abs_time)`. -/
  tryLockSharedUntil : σ → TimePoint → Time → TimedOutcome Bool σ

/-- The \oldconcept{SharedLockable} operations of a \oldconcept{SharedTimedLockable} mutex. -/
def SharedTimedLockable.toLockable (S : SharedTimedLockable σ) : Lockable σ :=
  ⟨S.lockShared, S.tryLockShared, S.unlockShared⟩

/-- A shared timed mutex as a `SharedTimedLockable` over `MutexState`, as
seen by `t`. -/
def sharedTimedMutexLockable (I : MutexImpl) (t : Thread) : SharedTimedLockable MutexState where
  lockShared s := (refSharedOps .sharedTimedMutex I).lockShared t s
  tryLockShared s := (refSharedOps .sharedTimedMutex I).tryLockShared t s
  unlockShared s := (refSharedOps .sharedTimedMutex I).unlockShared t s
  tryLockSharedFor s rel start := (refSharedOps .sharedTimedMutex I).tryLockSharedFor t rel start s
  tryLockSharedUntil s abs start := (refSharedOps .sharedTimedMutex I).tryLockSharedUntil t abs start s

/-- The locking members of `shared_lock<Mutex>` over a \oldconcept{SharedTimedLockable}
mutex: `lock`, `try_lock`, `try_lock_until`, `try_lock_for` and `unlock`
delegate to `lock_shared`, `try_lock_shared`, `try_lock_shared_until`,
`try_lock_shared_for` and `unlock_shared` respectively
([thread.lock.shared.locking]). -/
structure SharedLockMembers (σ : Type) (S : SharedTimedLockable σ) where
  /-- `lock()`. -/
  lock : LockObj σ → Outcome Unit (LockObj σ)
  /-- `try_lock()`. -/
  try_lock : LockObj σ → Outcome Bool (LockObj σ)
  /-- `try_lock_until(abs_time)`. -/
  try_lock_until : LockObj σ → TimePoint → Time → Outcome Bool (LockObj σ)
  /-- `try_lock_for(rel_time)`. -/
  try_lock_for : LockObj σ → Duration → Time → Outcome Bool (LockObj σ)
  /-- `unlock()`. -/
  unlock : LockObj σ → Outcome Unit (LockObj σ)

/-- [thread.lock.shared.locking]: every member of `shared_lock` has the
semantics of the corresponding shared operation of the mutex, with the
same error conditions as `unique_lock`. -/
structure MeetsSharedLockRequirements (σ : Type) (S : SharedTimedLockable σ)
    (M : SharedLockMembers σ S) : Prop where
  lock : ∀ s, MemberOK .resourceDeadlockWouldOccur s.owns S.lockShared (fun _ => true) s (M.lock s)
  try_lock : ∀ s, MemberOK .resourceDeadlockWouldOccur s.owns S.tryLockShared id s (M.try_lock s)
  try_lock_until : ∀ s abs start, MemberOK .resourceDeadlockWouldOccur s.owns
    (fun m => (S.tryLockSharedUntil m abs start).outcome) id s (M.try_lock_until s abs start)
  try_lock_for : ∀ s rel start, MemberOK .resourceDeadlockWouldOccur s.owns
    (fun m => (S.tryLockSharedFor m rel start).outcome) id s (M.try_lock_for s rel start)
  unlock : ∀ s, MemberOK .operationNotPermitted (!s.owns) S.unlockShared (fun _ => false) s (M.unlock s)

/-- Reference members of `shared_lock`. -/
def refSharedLockMembers (S : SharedTimedLockable σ) : SharedLockMembers σ S where
  lock s := s.member .resourceDeadlockWouldOccur s.owns S.lockShared (fun _ => true)
  try_lock s := s.member .resourceDeadlockWouldOccur s.owns S.tryLockShared id
  try_lock_until s abs start :=
    s.member .resourceDeadlockWouldOccur s.owns (fun m => (S.tryLockSharedUntil m abs start).outcome) id
  try_lock_for s rel start :=
    s.member .resourceDeadlockWouldOccur s.owns (fun m => (S.tryLockSharedFor m rel start).outcome) id
  unlock s := s.member .operationNotPermitted (!s.owns) S.unlockShared (fun _ => false)

/-- The reference members of `shared_lock` meet the requirements. -/
theorem refSharedLockMembers_meets (S : SharedTimedLockable σ) :
    MeetsSharedLockRequirements σ S (refSharedLockMembers S) :=
  ⟨fun s => LockObj.member_ok _ _ _ _ s, fun s => LockObj.member_ok _ _ _ _ s,
   fun s _ _ => LockObj.member_ok _ _ _ _ s, fun s _ _ => LockObj.member_ok _ _ _ _ s,
   fun s => LockObj.member_ok _ _ _ _ s⟩

/-- `shared_lock::lock()` delegates to `lock_shared()` and yields ownership
when the mutex's `lock_shared()` returns ([thread.lock.shared.locking]/1–2). -/
theorem MeetsSharedLockRequirements.lock_returns {σ : Type} {S : SharedTimedLockable σ}
    {M : SharedLockMembers σ S} (h : MeetsSharedLockRequirements σ S M) {m m' : σ}
    (hm : S.lockShared m = .returns () m') : M.lock ⟨some m, false⟩ = .returns () ⟨some m', true⟩ := by
  rw [(h.lock ⟨some m, false⟩).delegate rfl rfl, hm]

/-- `shared_lock::try_lock()` delegates to `try_lock_shared()`. -/
theorem MeetsSharedLockRequirements.try_lock_returns {σ : Type} {S : SharedTimedLockable σ}
    {M : SharedLockMembers σ S} (h : MeetsSharedLockRequirements σ S M) {m m' : σ} {r : Bool}
    (hm : S.tryLockShared m = .returns r m') : M.try_lock ⟨some m, false⟩ = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock ⟨some m, false⟩).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `shared_lock::try_lock_for(rel_time)` delegates to
`try_lock_shared_for(rel_time)`. -/
theorem MeetsSharedLockRequirements.try_lock_for_returns {σ : Type} {S : SharedTimedLockable σ}
    {M : SharedLockMembers σ S} (h : MeetsSharedLockRequirements σ S M) {m m' : σ} {r : Bool}
    {rel : Duration} {start finish : Time}
    (hm : S.tryLockSharedFor m rel start = ⟨.returns r m', finish⟩) :
    M.try_lock_for ⟨some m, false⟩ rel start = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock_for ⟨some m, false⟩ rel start).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `shared_lock::try_lock_until(abs_time)` delegates to
`try_lock_shared_until(abs_time)`. -/
theorem MeetsSharedLockRequirements.try_lock_until_returns {σ : Type} {S : SharedTimedLockable σ}
    {M : SharedLockMembers σ S} (h : MeetsSharedLockRequirements σ S M) {m m' : σ} {r : Bool}
    {abs : TimePoint} {start finish : Time}
    (hm : S.tryLockSharedUntil m abs start = ⟨.returns r m', finish⟩) :
    M.try_lock_until ⟨some m, false⟩ abs start = .returns r ⟨some m', r⟩ := by
  rw [(h.try_lock_until ⟨some m, false⟩ abs start).delegate rfl rfl]
  simp only [hm]
  rfl

/-- `shared_lock::unlock()` delegates to `unlock_shared()`. -/
theorem MeetsSharedLockRequirements.unlock_returns {σ : Type} {S : SharedTimedLockable σ}
    {M : SharedLockMembers σ S} (h : MeetsSharedLockRequirements σ S M) {m m' : σ}
    (hm : S.unlockShared m = .returns () m') :
    M.unlock ⟨some m, true⟩ = .returns () ⟨some m', false⟩ := by
  rw [(h.unlock ⟨some m, true⟩).delegate rfl rfl, hm]

/-! ## Timed constructors ([thread.lock.unique.cons]/11–16, [thread.lock.shared.cons]/11–16) -/

/-- `unique_lock(m, abs_time)`: `owns == res`, where `res` is the value
returned by `m.try_lock_until(abs_time)`. -/
theorem timedCtor_until {σ : Type} (T : TimedLockable σ) (m m' : σ) {r : Bool} (abs : TimePoint)
    (start finish : Time) (h : T.tryLockUntil m abs start = ⟨.returns r m', finish⟩) :
    timedCtor T (.timedUntil abs) m start = some ⟨some m', r⟩ := by
  simp only [timedCtor, h]

/-- `unique_lock(m, rel_time)`: `owns == res`, where `res` is the value
returned by `m.try_lock_for(rel_time)`. -/
theorem timedCtor_for {σ : Type} (T : TimedLockable σ) (m m' : σ) {r : Bool} (rel : Duration)
    (start finish : Time) (h : T.tryLockFor m rel start = ⟨.returns r m', finish⟩) :
    timedCtor T (.timedFor rel) m start = some ⟨some m', r⟩ := by
  simp only [timedCtor, h]

/-- If the timed operation throws, the timed constructor throws and the
object does not own a lock. -/
theorem timedCtor_throws {σ : Type} (T : TimedLockable σ) (m : σ) (e : Exception) (rel : Duration)
    (start finish : Time) (h : T.tryLockFor m rel start = ⟨.throws e m, finish⟩) :
    timedCtor T (.timedFor rel) m start = some ⟨some m, false⟩ := by
  simp only [timedCtor, h]

/-- The `try_to_lock` constructor yields ownership iff `m.try_lock()`
returned `true` ([thread.lock.unique.cons]/6–7: Effects: calls
`m.try_lock()`; Ensures `pm == addressof(m)` and `owns == res`). -/
theorem uniqueLockOps_ctor_tryLock {σ : Type} (L : Lockable σ) (m m' : σ) (r : Bool) (start : Time)
    (h : L.tryLock m = .returns r m') :
    (uniqueLockOps L).ctor .tryLock m start = some ⟨some m', r⟩ := by
  simp only [uniqueLockOps, h]

/-- The adopting constructor throws nothing ([thread.lock.unique.cons]/10,
[thread.lock.shared.cons]/10): it always constructs an object owning the
lock on the mutex. -/
theorem uniqueLockOps_ctor_adopt_nothrow {σ : Type} (L : Lockable σ) (m : σ) (start : Time) :
    (uniqueLockOps L).ctor .adopt m start ≠ none ∧
      ∀ s ∈ (uniqueLockOps L).ctor .adopt m start, s.owns = true ∧ s.mu = some m := by
  simp only [uniqueLockOps, Option.mem_some_iff]
  exact ⟨fun h => absurd h (by simp), fun s hs => hs ▸ ⟨rfl, rfl⟩⟩

end CppStd.Threads.Part05
