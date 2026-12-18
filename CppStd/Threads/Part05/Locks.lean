import CppStd.Threads.Part05.SharedMutex
set_option linter.unusedSimpArgs false
/-!
# Locks ([thread.lock]) and generic locking algorithms ([thread.lock.algorithm])

The tag types ([thread.lock.general]), `lock_guard` ([thread.lock.guard]),
`scoped_lock` ([thread.lock.scoped]), `unique_lock` ([thread.lock.unique]) and
`shared_lock` ([thread.lock.shared]) are modelled generically over a
`Lockable` (the abstract operations of a mutex object) and an optional set of
timed operations. A lock object associates itself with a mutex object (or no
mutex at all) and records whether it owns a lock on it.
-/

namespace CppStd.Threads.Part05

/-! ## Lockable objects -/

/-- The \oldconcept{Lockable} requirements ([thread.req.lockable.req]) for a
mutex object with abstract state `σ`: the three expressions. -/
structure Lockable (σ : Type) where
  /-- `m.lock()`. -/
  lock : σ → Outcome Unit σ
  /-- `m.try_lock()`. -/
  tryLock : σ → Outcome Bool σ
  /-- `m.unlock()`. -/
  unlock : σ → Outcome Unit σ

/-- A mutex of kind `k` as a `Lockable` over `MutexState`, via the reference
operations, as seen by thread `t`. -/
def mutexLockable (k : MutexKind) (I : MutexImpl) (t : Thread) : Lockable MutexState :=
  ⟨fun s => (refOps k I).lock t s, fun s => (refOps k I).tryLock t s, fun s => (refOps k I).unlock t s⟩

/-- A `Lockable` with the two timed expressions
([thread.req.lockable.req], `TimedLockable`). -/
structure TimedLockable (σ : Type) extends Lockable σ where
  tryLockFor : σ → Duration → Time → TimedOutcome Bool σ
  tryLockUntil : σ → TimePoint → Time → TimedOutcome Bool σ

/-- A timed mutex as a `TimedLockable` over `MutexState`. -/
def timedMutexLockable (k : MutexKind) (I : MutexImpl) (t : Thread) : TimedLockable MutexState where
  lock s := (refOps k I).lock t s
  tryLock s := (refOps k I).tryLock t s
  unlock s := (refOps k I).unlock t s
  tryLockFor s rel start := (refTimedOps k I).tryLockFor t rel start s
  tryLockUntil s abs start := (refTimedOps k I).tryLockUntil t abs start s

/-- Re-tag the state of an outcome. -/
def Outcome.mapState {α σ σ' : Type} (f : σ → σ') : Outcome α σ → Outcome α σ'
  | .returns a s => .returns a (f s)
  | .throws e s => .throws e (f s)
  | .blocks => .blocks

theorem Outcome.mapState_returns {α σ σ' : Type} (f : σ → σ') (a : α) (s : σ) :
    (Outcome.returns a s).mapState f = .returns a (f s) := rfl

/-! ## Tag types ([thread.lock.general]) -/

/-- The tag types `defer_lock_t`, `try_to_lock_t` and `adopt_lock_t`. -/
inductive LockTag where
  /-- `defer_lock_t`: do not acquire ownership. -/
  | deferLock
  /-- `try_to_lock_t`: attempt without blocking. -/
  | tryToLock
  /-- `adopt_lock_t`: assume ownership (Precondition: the thread holds a
  non-shared lock). -/
  | adoptLock
  deriving DecidableEq, Repr, Inhabited

/-- The objects `defer_lock`, `try_to_lock`, `adopt_lock`. -/
def defer_lock : LockTag := .deferLock
def try_to_lock : LockTag := .tryToLock
def adopt_lock : LockTag := .adoptLock

/-- The construction strategies of the lock templates. -/
inductive LockStrategy (σ : Type) where
  /-- `lock()` on the mutex. -/
  | lock
  /-- `try_lock()`. -/
  | tryLock
  /-- Do not lock. -/
  | defer
  /-- Adopt an existing lock. -/
  | adopt
  /-- `try_lock_for(rel_time)`. -/
  | timedFor (rel : Duration)
  /-- `try_lock_until(abs_time)`. -/
  | timedUntil (abs : TimePoint)
  deriving DecidableEq, Repr

/-- The strategy selected by a tag. -/
def LockStrategy.ofTag (σ : Type) : LockTag → LockStrategy σ
  | .deferLock => .defer
  | .tryToLock => .tryLock
  | .adoptLock => .adopt

/-! ## Lock objects ([thread.lock.unique.general]) -/

/-- The state of a `unique_lock`/`lock_guard`/`shared_lock` object: the
mutex object it references (if any) and whether it owns a lock. -/
structure LockObj (σ : Type) where
  /-- The referenced mutex object; `none` after default construction,
  a move, or `release()`. -/
  mu : Option σ
  /-- `owns_lock()`. -/
  owns : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The operations of a `unique_lock`-like object over a `Lockable`.
Precondition violations (which are undefined behavior) yield `none`:
"no requirements". -/
def LockObj.ok (b : Bool) (o : Outcome α σ) : Option (Outcome α σ) := if b then some o else none

/-- Apply an operation to the referenced mutex when it exists and the
precondition `pre` holds; otherwise `none` (no requirements). -/
def withMutex (_L : Lockable σ) (s : LockObj σ) (pre : Bool) (f : σ → Outcome α (LockObj σ)) :
    Option (Outcome α (LockObj σ)) :=
  match s.mu with
  | some m => if pre then some (f m) else none
  | none => none

/-- `unique_lock` ([thread.lock.unique]) over a lockable `L`: a model of its
members as functions on `LockObj σ`. -/
structure UniqueLockOps (σ : Type) (L : Lockable σ) where
  /-- Construction with a mutex and a strategy; `none` if the construction
  blocks (the object is never created) or the strategy is unavailable. -/
  ctor : LockStrategy σ → σ → Time → Option (LockObj σ)
  /-- Destructor: unlocks if it owns a lock. -/
  dtor : LockObj σ → Option (Outcome Unit (LockObj σ))
  /-- `lock()`: Precondition: `mutex() != nullptr && !owns_lock()`. -/
  lock : LockObj σ → Option (Outcome Unit (LockObj σ))
  /-- `try_lock()`: Precondition: same. -/
  try_lock : LockObj σ → Option (Outcome Bool (LockObj σ))
  /-- `unlock()`: Precondition: `owns_lock()`. -/
  unlock : LockObj σ → Option (Outcome Unit (LockObj σ))
  /-- `release()`. -/
  release : LockObj σ → Option σ × LockObj σ
  /-- `owns_lock()`. -/
  owns_lock : LockObj σ → Bool
  /-- `mutex()`. -/
  mutex : LockObj σ → Option σ

/-- Reference `unique_lock` operations for the non-timed strategies; the
timed strategies are supplied by `timedCtor`. -/
def uniqueLockOps (L : Lockable σ) : UniqueLockOps σ L where
  ctor := fun strat s _start =>
    match strat with
    | .lock => match L.lock s with
        | .returns _ s' => some ⟨some s', true⟩
        | .throws _ s' => some ⟨some s', false⟩
        | .blocks => none
    | .tryLock => match L.tryLock s with
        | .returns r s' => some ⟨some s', r⟩
        | .throws _ s' => some ⟨some s', false⟩
        | .blocks => none
    | .defer => some ⟨some s, false⟩
    | .adopt => some ⟨some s, true⟩
    | .timedFor _ | .timedUntil _ => none
  dtor s := if s.owns then (s.mu.map fun m => (L.unlock m).mapState fun m' => ⟨some m', false⟩) else some (.returns () s)
  lock s := withMutex L s (!s.owns) (fun m =>
    match L.lock m with
    | .returns _ s' => .returns () ⟨some s', true⟩
    | .throws e s' => .throws e ⟨some s', false⟩
    | .blocks => .blocks)
  try_lock s := withMutex L s (!s.owns) (fun m =>
    match L.tryLock m with
    | .returns r s' => .returns r ⟨some s', r⟩
    | .throws e s' => .throws e ⟨some s', false⟩
    | .blocks => .blocks)
  unlock s := withMutex L s s.owns (fun m =>
    match L.unlock m with
    | .returns _ s' => .returns () ⟨some s', false⟩
    | .throws e s' => .throws e ⟨some s', true⟩
    | .blocks => .blocks)
  release s := (s.mu, ⟨none, false⟩)
  owns_lock s := s.owns
  mutex s := s.mu

/-- Construction with a timed strategy for a `TimedLockable`
([thread.lock.unique.cons]/9–10): `owns_lock()` is `true` iff the timed
`try_lock` returned `true`. -/
def timedCtor (L : TimedLockable σ) : LockStrategy σ → σ → Time → Option (LockObj σ)
  | .timedFor rel, s, start =>
    match L.tryLockFor s rel start with
    | ⟨.returns r s', _⟩ => some ⟨some s', r⟩
    | ⟨.throws _ _, _⟩ => some ⟨some s, false⟩
    | ⟨.blocks, _⟩ => none
  | .timedUntil abs, s, start =>
    match L.tryLockUntil s abs start with
    | ⟨.returns r s', _⟩ => some ⟨some s', r⟩
    | ⟨.throws _ _, _⟩ => some ⟨some s, false⟩
    | ⟨.blocks, _⟩ => none
  | _, _, _ => none

/-! ### Properties of the reference operations -/

theorem uniqueLockOps_owns_lock {σ : Type} (L : Lockable σ) (s : LockObj σ) :
    (uniqueLockOps L).owns_lock s = s.owns := rfl

theorem uniqueLockOps_mutex {σ : Type} (L : Lockable σ) (s : LockObj σ) :
    (uniqueLockOps L).mutex s = s.mu := rfl

/-- `release()` disassociates the mutex and leaves the object not owning. -/
theorem uniqueLockOps_release {σ : Type} (L : Lockable σ) (s : LockObj σ) :
    (uniqueLockOps L).release s = (s.mu, ⟨none, false⟩) := rfl

/-- The destructor of an owning lock calls `unlock()` on the mutex and the
object no longer owns the lock. -/
theorem uniqueLockOps_dtor_owns {σ : Type} (L : Lockable σ) (m : σ) :
    (uniqueLockOps L).dtor ⟨some m, true⟩ = some ((L.unlock m).mapState fun m' => ⟨some m', false⟩) := by
  simp [uniqueLockOps]

/-- The destructor of a non-owning lock has no effect. -/
theorem uniqueLockOps_dtor_not_owns {σ : Type} (L : Lockable σ) (s : LockObj σ) (h : s.owns = false) :
    (uniqueLockOps L).dtor s = some (.returns () s) := by
  simp [uniqueLockOps, h]

/-- The locking constructor yields ownership when the mutex's `lock()`
returns. -/
theorem uniqueLockOps_ctor_lock {σ : Type} (L : Lockable σ) (m : σ) (m' : σ) (start : Time)
    (h : L.lock m = .returns () m') :
    (uniqueLockOps L).ctor .lock m start = some ⟨some m', true⟩ := by
  simp [uniqueLockOps, h]

/-- If the mutex's `lock()` throws during construction, the construction
throws and no object exists with ownership. -/
theorem uniqueLockOps_ctor_lock_throws {σ : Type} (L : Lockable σ) (m : σ) (m' : σ) (start : Time)
    (e : Exception) (h : L.lock m = .throws e m') :
    (uniqueLockOps L).ctor .lock m start = some ⟨some m', false⟩ := by
  simp [uniqueLockOps, h]

/-- The deferring constructor does not lock. -/
theorem uniqueLockOps_ctor_defer {σ : Type} (L : Lockable σ) (m : σ) (start : Time) :
    (uniqueLockOps L).ctor .defer m start = some ⟨some m, false⟩ := by
  simp [uniqueLockOps]

/-- The adopting constructor owns the lock. -/
theorem uniqueLockOps_ctor_adopt {σ : Type} (L : Lockable σ) (m : σ) (start : Time) :
    (uniqueLockOps L).ctor .adopt m start = some ⟨some m, true⟩ := by
  simp [uniqueLockOps]

/-- The timed strategies are unavailable without a `TimedLockable`. -/
theorem uniqueLockOps_ctor_timed_none {σ : Type} (L : Lockable σ) (m : σ) (start : Time)
    (st : LockStrategy σ) (h : st = .timedFor Duration.zero ∨ st = .timedUntil ⟨0⟩) :
    (uniqueLockOps L).ctor st m start = none := by
  rcases h with h | h <;> rw [h] <;> simp [uniqueLockOps]

/-- `lock()` yields ownership when the mutex's `lock()` returns. -/
theorem uniqueLockOps_lock_returns {σ : Type} (L : Lockable σ) (m : σ) (m' : σ)
    (h : L.lock m = .returns () m') :
    (uniqueLockOps L).lock ⟨some m, false⟩ = some (.returns () ⟨some m', true⟩) := by
  unfold uniqueLockOps withMutex
  simp only [ite_true]
  rw [h]
  rfl

/-- If the mutex's `lock()` throws, `owns_lock()` stays `false`
([thread.lock.unique.locking]: Throws: Any exception thrown by `m.lock()`). -/
theorem uniqueLockOps_lock_throws {σ : Type} (L : Lockable σ) (m : σ) (m' : σ) (e : Exception)
    (h : L.lock m = .throws e m') :
    (uniqueLockOps L).lock ⟨some m, false⟩ = some (.throws e ⟨some m', false⟩) := by
  unfold uniqueLockOps withMutex
  simp only [ite_true]
  rw [h]
  rfl

/-- `lock()` blocks when the mutex's `lock()` blocks. -/
theorem uniqueLockOps_lock_blocks {σ : Type} (L : Lockable σ) (m : σ)
    (h : L.lock m = .blocks) :
    (uniqueLockOps L).lock ⟨some m, false⟩ = some .blocks := by
  unfold uniqueLockOps withMutex
  simp only [ite_true]
  rw [h]
  rfl

/-- `try_lock()` returns `true` and owns iff the mutex's `try_lock()`
returned `true`. -/
theorem uniqueLockOps_tryLock {σ : Type} (L : Lockable σ) (m : σ) (r : Bool) (m' : σ)
    (h : L.tryLock m = .returns r m') :
    (uniqueLockOps L).try_lock ⟨some m, false⟩ = some (.returns r ⟨some m', r⟩) := by
  cases r <;> unfold uniqueLockOps withMutex <;> simp only [ite_true] <;> rw [h] <;> rfl

/-- `unlock()` requires ownership; it then relinquishes it. -/
theorem uniqueLockOps_unlock {σ : Type} (L : Lockable σ) (m : σ) (m' : σ)
    (h : L.unlock m = .returns () m') :
    (uniqueLockOps L).unlock ⟨some m, true⟩ = some (.returns () ⟨some m', false⟩) := by
  unfold uniqueLockOps withMutex
  simp only [ite_true]
  rw [h]

/-- Precondition violations have no requirements: `lock()` on an owning
lock, `unlock()` on a non-owning lock. -/
theorem uniqueLockOps_pre_violation {σ : Type} (L : Lockable σ) (m : σ) :
    (uniqueLockOps L).lock ⟨some m, true⟩ = none ∧
    (uniqueLockOps L).unlock ⟨some m, false⟩ = none ∧
    (uniqueLockOps L).lock ⟨none, false⟩ = none := by
  unfold uniqueLockOps withMutex
  simp only [Bool.not_true]
  all_goals first | rfl | (simp only [Bool.false_eq_true, ite_false])
  exact ⟨trivial, trivial, trivial⟩

/-! ## `lock_guard` ([thread.lock.guard]) -/

/-- `lock_guard<Mutex>`: no default constructor, no copy or move; constructed
by locking or by adopting a lock; the destructor unlocks. -/
structure LockGuardOps (σ : Type) (L : Lockable σ) where
  /-- Construction: `.deferLock` stands for the locking constructor,
  `.adoptLock` for the constructor taking `adopt_lock_t`. -/
  ctor : LockTag → σ → Option (LockObj σ)
  /-- Destructor: unlocks. -/
  dtor : LockObj σ → Outcome Unit (LockObj σ)
  /-- Copy and move are deleted. -/
  copyable : Bool := false

/-- Reference `lock_guard`. -/
def lockGuardOps (L : Lockable σ) : LockGuardOps σ L where
  ctor tag m := match tag with
    | .adoptLock => some ⟨some m, true⟩
    | .deferLock => match L.lock m with
        | .returns _ m' => some ⟨some m', true⟩
        | .throws _ _ => none
        | .blocks => none
    | .tryToLock => none
  dtor s :=
    match s.mu with
    | some m => (L.unlock m).mapState fun m' => ⟨some m', false⟩
    | none => .returns () s

/-- A constructed `lock_guard` always owns its lock: there is no `release()`
and no default constructor. -/
theorem lockGuardOps_owns {σ : Type} (L : Lockable σ) (tag : LockTag) (m : σ) :
    ∀ s ∈ (lockGuardOps L).ctor tag m, s.owns = true := by
  cases tag <;> simp [lockGuardOps] <;> split <;> simp

/-- `lock_guard` is not copyable or movable. -/
theorem lockGuardOps_not_copyable {σ : Type} (L : Lockable σ) : (lockGuardOps L).copyable = false := rfl

/-! ## Generic locking algorithms ([thread.lock.algorithm]) -/

/-- The state after `unlock()`, when it returns. -/
def Lockable.unlockState (L : Lockable σ) (m : σ) : σ :=
  match L.unlock m with
  | .returns _ s => s
  | .throws _ s => s
  | .blocks => m

/-- Sequential locking, the reference sequence of `lock()` calls used for
`lock(L1&, L2&, ...)`: locks each in order; if one throws, every
previously locked mutex is `unlock()`ed and the exception propagates; if one
blocks, the call blocks. -/
def lockAllFrom (L : Lockable σ) : List σ → List σ → Outcome Unit (List σ)
  | [], acc => .returns () acc.reverse
  | m :: ms, acc =>
    match L.lock m with
    | .returns _ m' => lockAllFrom L ms (m' :: acc)
    | .throws e m' => .throws e (acc.reverse.map L.unlockState ++ (m' :: ms))
    | .blocks => .blocks

/-- Sequential `lock()` over a list of mutex objects. -/
def lockAllSeq (L : Lockable σ) (ms : List σ) : Outcome Unit (List σ) := lockAllFrom L ms []

/-- `try_lock(L1&, L2&, L3&...)`: calls `try_lock()` for each argument in
order until one fails; on failure every prior argument is `unlock()`ed and
the remaining arguments (including the failing one) are left as they are.
Returns `-1` if all succeeded, else the zero-based index of the failure. -/
def tryLockFrom (L : Lockable σ) : Nat → List σ → List σ → Int × List σ
  | _, [], acc => (-1, acc.reverse)
  | i, m :: ms, acc =>
    match L.tryLock m with
    | .returns true m' => tryLockFrom L (i + 1) ms (m' :: acc)
    | .returns false _ => (i, acc.reverse.map L.unlockState ++ (m :: ms))
    | .throws _ m' => (i, acc.reverse.map L.unlockState ++ (m' :: ms))
    | .blocks => (i, acc.reverse.map L.unlockState ++ (m :: ms))

/-- `try_lock` over a list of mutex objects. -/
def tryLockAll (L : Lockable σ) (ms : List σ) : Int × List σ := tryLockFrom L 0 ms []

/-- If every `try_lock()` succeeds, `try_lock` returns `-1` and the mutex
objects are in their post-`try_lock` states. -/
theorem tryLockAll_all_true {σ : Type} (L : Lockable σ) (f : σ → σ)
    (h : ∀ m, L.tryLock m = .returns true (f m)) (ms : List σ) :
    tryLockAll L ms = (-1, ms.map f) := by
  unfold tryLockAll
  have gen : ∀ ms (acc : List σ) (n : Nat), tryLockFrom L n ms acc = (-1, acc.reverse ++ ms.map f) := by
    intro ms
    induction ms with
    | nil => intro acc n; simp [tryLockFrom]
    | cons m ms ih =>
      intro acc n
      rw [tryLockFrom, h m]
      simp only
      rw [ih (f m :: acc) (n + 1)]
      simp [List.reverse_cons, List.append_assoc]
  rw [gen ms []]
  simp

/-- `try_lock` returns either `-1` (all locked) or an index within the list. -/
theorem tryLockAll_index {σ : Type} (L : Lockable σ) (ms : List σ) (i : Int) (out : List σ)
    (h : tryLockAll L ms = (i, out)) : i = -1 ∨ 0 ≤ i ∧ i < ms.length := by
  unfold tryLockAll at h
  have gen : ∀ ms (acc : List σ) (n : Nat), tryLockFrom L n ms acc = (i, out) →
      i = -1 ∨ (n : Int) ≤ i ∧ i < n + ms.length := by
    intro ms
    induction ms with
    | nil =>
      intro acc n h'
      rw [tryLockFrom] at h'
      rcases h' with ⟨rfl, _⟩
      exact Or.inl rfl
    | cons m ms ih =>
      intro acc n h'
      rw [tryLockFrom] at h'
      split at h'
      · rcases ih _ (n + 1) h' with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by simp; omega⟩
      all_goals injection h' with h1 _; subst h1; exact Or.inr ⟨Int.le_refl _, by simp; omega⟩
  rcases gen ms [] 0 h with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨by omega, by simpa using h'.2⟩

/-- The output of `try_lock` has the same length as the input. -/
theorem tryLockAll_length {σ : Type} (L : Lockable σ) (ms : List σ) (i : Int) (out : List σ)
    (h : tryLockAll L ms = (i, out)) : out.length = ms.length := by
  unfold tryLockAll at h
  have gen : ∀ ms (acc : List σ) (n : Nat) (i : Int) (out : List σ),
      tryLockFrom L n ms acc = (i, out) → out.length = acc.length + ms.length := by
    intro ms
    induction ms with
    | nil =>
      intro acc n i out h'
      rw [tryLockFrom] at h'
      rcases h' with ⟨rfl, rfl⟩
      simp [List.length_reverse]
    | cons m ms ih =>
      intro acc n i out h'
      rw [tryLockFrom] at h'
      split at h'
      · have := ih _ _ _ _ h'
        simp only [List.length_cons] at this ⊢
        omega
      · rcases h' with ⟨rfl, rfl⟩
        simp
      · rcases h' with ⟨rfl, rfl⟩
        simp
      · rcases h' with ⟨rfl, rfl⟩
        simp
  rw [gen ms [] 0 i out h]
  simp

/-- Sequential `lock` returns when every `lock()` returns and then all
mutex objects are locked. -/
theorem lockAllSeq_all_return {σ : Type} (L : Lockable σ) (f : σ → σ)
    (h : ∀ m, L.lock m = .returns () (f m)) (ms : List σ) :
    lockAllSeq L ms = .returns () (ms.map f) := by
  unfold lockAllSeq
  have gen : ∀ ms (acc : List σ), lockAllFrom L ms acc = .returns () (acc.reverse ++ ms.map f) := by
    intro ms
    induction ms with
    | nil => intro acc; simp [lockAllFrom]
    | cons m ms ih =>
      intro acc
      rw [lockAllFrom, h m]
      simp only
      rw [ih (f m :: acc)]
      simp [List.reverse_cons, List.append_assoc]
  rw [gen ms []]
  simp

/-- If some `lock()` throws, the previously locked mutex objects are
unlocked and the exception propagates ([thread.lock.algorithm]/5). -/
theorem lockAllFrom_throws {σ : Type} (L : Lockable σ) (m : σ) (e : Exception) (m' : σ)
    (ms : List σ) (acc : List σ) (h : L.lock m = .throws e m') :
    lockAllFrom L (m :: ms) acc = .throws e (acc.reverse.map L.unlockState ++ (m' :: ms)) := by
  rw [lockAllFrom, h]

/-- `lockAllSeq` does not depend on the `try_lock()` operation of the
lockable: its sequence of calls uses only `lock()` and `unlock()`
([thread.lock.algorithm]/5: Effects: "a sequence of calls to lock(),
try_lock(), or unlock()"). -/
theorem lockAllFrom_independent_of_tryLock (L : Lockable σ) (tryLock' : σ → Outcome Bool σ) :
    ∀ (ms : List σ) (acc : List σ),
      lockAllFrom ⟨L.lock, tryLock', L.unlock⟩ ms acc = lockAllFrom L ms acc := by
  intro ms
  induction ms with
  | nil => intro acc; rfl
  | cons m ms ih =>
    intro acc
    rw [lockAllFrom, lockAllFrom]
    have hl : (⟨L.lock, tryLock', L.unlock⟩ : Lockable σ).lock m = L.lock m := rfl
    have hu : (⟨L.lock, tryLock', L.unlock⟩ : Lockable σ).unlockState = L.unlockState := rfl
    rw [hl]
    cases h : L.lock m with
    | returns _ m' => exact ih (m' :: acc)
    | throws e m' => rw [hu]
    | blocks => rfl

/-- The sequence of calls performed by `lockAllSeq` uses only `lock()` and
`unlock()`: no `try_lock()` is involved. -/
theorem lockAllSeq_calls_only_lock_unlock (L : Lockable σ) (tryLock' : σ → Outcome Bool σ)
    (ms : List σ) : lockAllSeq ⟨L.lock, tryLock', L.unlock⟩ ms = lockAllSeq L ms :=
  lockAllFrom_independent_of_tryLock L tryLock' ms []

/-- Dually, `tryLockAll` uses only `try_lock()` and `unlock()`: its result
does not depend on the `lock()` operation of the lockable
([thread.lock.algorithm]/2: Effects). -/
theorem tryLockFrom_independent_of_lock (L : Lockable σ) (lock' : σ → Outcome Unit σ) :
    ∀ (i : Nat) (ms : List σ) (acc : List σ),
      tryLockFrom ⟨lock', L.tryLock, L.unlock⟩ i ms acc = tryLockFrom L i ms acc := by
  intro i ms
  induction ms generalizing i with
  | nil => intro acc; rfl
  | cons m ms ih =>
    intro acc
    rw [tryLockFrom, tryLockFrom]
    have ht : (⟨lock', L.tryLock, L.unlock⟩ : Lockable σ).tryLock m = L.tryLock m := rfl
    have hu : (⟨lock', L.tryLock, L.unlock⟩ : Lockable σ).unlockState = L.unlockState := rfl
    rw [ht]
    cases h : L.tryLock m with
    | returns r m' =>
      cases r with
      | true => exact ih (i + 1) (m' :: acc)
      | false => rw [hu]
    | throws e m' => rw [hu]
    | blocks => rw [hu]

/-- `tryLockAll` uses only `try_lock()` and `unlock()`. -/
theorem tryLockAll_calls_only_try_lock_unlock (L : Lockable σ) (lock' : σ → Outcome Unit σ)
    (ms : List σ) : tryLockAll ⟨lock', L.tryLock, L.unlock⟩ ms = tryLockAll L ms :=
  tryLockFrom_independent_of_lock L lock' 0 ms []

/-- When the `lock()` of some argument throws, every argument locked before
it is `unlock()`ed: the call sequence is `lock()` for each argument before
the throwing one, then `unlock()` for each of them in reverse order of
locking ([thread.lock.algorithm]/5). -/
theorem lockAllSeq_throws_unlocks_all (L : Lockable σ) (e : Exception) (m m' : σ) (ms : List σ)
    (h : L.lock m = .throws e m') (acc : List σ) :
    lockAllFrom L (m :: ms) acc = .throws e (acc.reverse.map L.unlockState ++ (m' :: ms)) :=
  lockAllFrom_throws L m e m' ms acc h

/-! ## `scoped_lock` ([thread.lock.scoped]) -/

/-- `scoped_lock<MutexTypes...>`: owns a list of mutex objects; the
destructor unlocks each. -/
structure ScopedLockOps (σ : Type) (L : Lockable σ) where
  /-- Construction by locking all (via `lock()`), or adopting. -/
  ctor : LockTag → List σ → Option (List σ)
  /-- Destructor: unlocks each in order. -/
  dtor : List σ → List (Outcome Unit σ)
  /-- Copy and move are deleted. -/
  copyable : Bool := false

/-- Reference `scoped_lock`: locking construction uses `lockAllSeq`
(the sequential model of the generic `lock` algorithm); the adopting
construction assumes ownership. -/
def scopedLockOps (L : Lockable σ) : ScopedLockOps σ L where
  ctor tag ms := match tag with
    | .adoptLock => some ms
    | _ => match lockAllSeq L ms with
        | .returns _ ms' => some ms'
        | _ => none
  dtor ms := ms.map L.unlock

/-- The adopting constructor throws nothing and owns every mutex. -/
theorem scopedLockOps_adopt {σ : Type} (L : Lockable σ) (ms : List σ) :
    (scopedLockOps L).ctor .adoptLock ms = some ms := by simp [scopedLockOps]

/-- The destructor unlocks each mutex. -/
theorem scopedLockOps_dtor {σ : Type} (L : Lockable σ) (m : σ) (ms : List σ) :
    (scopedLockOps L).dtor (m :: ms) = L.unlock m :: ms.map L.unlock := by
  simp [scopedLockOps]

/-- `scoped_lock` is not copyable or movable. -/
theorem scopedLockOps_not_copyable {σ : Type} (L : Lockable σ) : (scopedLockOps L).copyable = false := rfl

end CppStd.Threads.Part05
