import CppStd.Threads.Part06.CondVarAny

/-!
# [thread.sema.general], [semaphore.syn], [thread.sema.cnt]: `counting_semaphore`

A semaphore is modelled by its exposition-only `counter` and the set of
threads blocked waiting for `counter` to be greater than zero. Every member
is a single atomic step (`SemaStep`), which is the formal content of
[thread.sema.cnt]/3 (no data races) and of the `\sync` clause of `release`.
-/

namespace CppStd.Threads.Part06

/-! ## [thread.sema.general] -/

/-- [thread.sema.general]/2: a counting semaphore models a non-negative
resource count; a binary semaphore has only two states. -/
inductive SemaphoreKind where
  /-- A counting semaphore: non-negative resource count. -/
  | counting
  /-- A binary semaphore: only two states. -/
  | binary
  deriving Repr, DecidableEq, Inhabited

/-- [thread.sema.general]/2 note: a binary semaphore should be more efficient
than a counting semaphore with a unit resource count; both are modelled by
the same state here. -/
def SemaphoreKind.unitCount : SemaphoreKind → Int
  | counting => 0
  | binary => 1

/-! ## [semaphore.syn]: header `<semaphore>` synopsis -/

/-- [semaphore.syn]/1: `template<ptrdiff_t least_max_value = implementation-defined>
class counting_semaphore;` The parameter is the least value `max()` may have. -/
structure CountingSemaphore (leastMaxValue : Int) where
  /-- Exposition-only `counter`. -/
  counter : Int
  /-- Threads blocked until `counter` is greater than zero. -/
  waiters : List ThreadId
  deriving Repr, DecidableEq, Inhabited

/-- [semaphore.syn]/1: `using binary_semaphore = counting_semaphore<1>;` -/
abbrev BinarySemaphore := CountingSemaphore 1

/-- The conformance of a program that instantiates `counting_semaphore` with a
negative `least_max_value` ([thread.sema.cnt]/2): the program is ill-formed. -/
def countingSemaphoreConformance (leastMaxValue : Int) : CppStd.Conformance :=
  if leastMaxValue ≥ 0 then .wellFormed else .illFormed

/-! ## [thread.sema.cnt]: class template `counting_semaphore` -/

/-- [thread.sema.cnt]/4: `max()` returns the maximum value of `counter`,
which is greater than or equal to `least_max_value`. -/
def CountingSemaphore.max (leastMaxValue : Int) : Int := leastMaxValue

theorem CountingSemaphore.max_ge (leastMaxValue : Int) :
    leastMaxValue ≤ CountingSemaphore.max leastMaxValue := Int.le_refl _

/-- [thread.sema.cnt]/5: the constructor `counting_semaphore(desired)`. -/
def sema_ctor (leastMaxValue : Int) : MemberSpec (CountingSemaphore leastMaxValue) Int Unit where
  expects _ desired := (0 ≤ desired) ∧ (desired ≤ CountingSemaphore.max leastMaxValue)
  effects _ desired s' _ := s' = ⟨desired, []⟩
  ensures _ _ _ _ := True
  throws := .none

/-- The precondition of `release` ([thread.sema.cnt]/6). -/
def SemaReleasePrecondition (leastMaxValue : Int) (s : CountingSemaphore leastMaxValue) (update : Int) :
    Prop := 0 ≤ update ∧ update ≤ CountingSemaphore.max leastMaxValue - s.counter

/-- [thread.sema.cnt]/6: `release(update)`: atomically `counter += update`,
then unblock any threads waiting for `counter` to be greater than zero. -/
def sema_release (leastMaxValue : Int) :
    MemberSpec (CountingSemaphore leastMaxValue) (ThreadId × Int) Unit where
  expects s a := SemaReleasePrecondition leastMaxValue s a.2
  effects s a s' _ := s' = ⟨s.counter + a.2, []⟩
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.sema.cnt]/8: `try_acquire()`: attempts to atomically decrement
`counter` if it is positive, without blocking; may fail spuriously. -/
def sema_tryAcquire (leastMaxValue : Int) :
    MemberSpec (CountingSemaphore leastMaxValue) ThreadId Bool where
  expects _ _ := True
  effects s _ s' r := (r = true → s.counter > 0 ∧ s' = ⟨s.counter - 1, s.waiters⟩) ∧
    (r = false → s' = s)
  ensures s _ s' r := r = true → s'.counter = s.counter - 1
  throws := .none

/-- [thread.sema.cnt]/9: "An implementation should ensure that `try_acquire`
does not consistently return `false` in the absence of contending semaphore
operations" — the recommended behavior. -/
def SemaTryAcquireRecommendation (leastMaxValue : Int) (tryAcquire : CountingSemaphore leastMaxValue →
    ThreadId → Bool × CountingSemaphore leastMaxValue) : Prop :=
  ∀ s t, s.counter > 0 → (tryAcquire s t).1 = true

/-- The atomic steps of the semaphore: the effects of the members above, as a
relation on states. Each member is one step ([thread.sema.cnt]/3). -/
inductive SemaStep (leastMaxValue : Int) : CountingSemaphore leastMaxValue → CountingSemaphore leastMaxValue → Prop where
  /-- `release(update)` by `t`. -/
  | release (t : ThreadId) (update : Int) (s : CountingSemaphore leastMaxValue)
      (h : SemaReleasePrecondition leastMaxValue s update) :
      SemaStep leastMaxValue s ⟨s.counter + update, []⟩
  /-- A successful `try_acquire()` by `t`. -/
  | tryAcquire (t : ThreadId) (s : CountingSemaphore leastMaxValue) (h : s.counter > 0) :
      SemaStep leastMaxValue s ⟨s.counter - 1, s.waiters⟩
  /-- A spurious failure of `try_acquire()` by `t`: no effect. -/
  | tryAcquireFail (t : ThreadId) (s : CountingSemaphore leastMaxValue) : SemaStep leastMaxValue s s

/-- A finite execution. -/
inductive SemaRun (leastMaxValue : Int) : CountingSemaphore leastMaxValue →
    List (CountingSemaphore leastMaxValue) → Prop where
  | nil (s : CountingSemaphore leastMaxValue) : SemaRun leastMaxValue s []
  | cons (s s' : CountingSemaphore leastMaxValue) (path : List (CountingSemaphore leastMaxValue))
      (st : SemaStep leastMaxValue s s') : SemaRun leastMaxValue s' path →
      SemaRun leastMaxValue s (s' :: path)

/-- The counter is never negative along an execution starting from a state
with non-negative counter ([thread.sema.general]/2). -/
theorem SemaStep.counter_nonneg {leastMaxValue : Int} {s s' : CountingSemaphore leastMaxValue}
    (st : SemaStep leastMaxValue s s') (h : s.counter ≥ 0) : s'.counter ≥ 0 := by
  cases st with
  | release _ _ _ hpre =>
      obtain ⟨h0, hmax⟩ := hpre
      dsimp
      omega
  | tryAcquire _ _ hpos => dsimp; omega
  | tryAcquireFail => exact h

theorem SemaRun.counter_nonneg {leastMaxValue : Int} {s : CountingSemaphore leastMaxValue}
    {path} (r : SemaRun leastMaxValue s path) (h : s.counter ≥ 0) :
    ∀ s' ∈ path, s'.counter ≥ 0 := by
  induction r with
  | nil => intro s' h'; simp at h'
  | cons s s' path st r ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact st.counter_nonneg h
      · exact ih (st.counter_nonneg h) u hu

/-- The order of the atomic steps of a run: `s₀` strongly happens before
`s₁` when `s₀` occurs earlier in the run. -/
def SemaRun.stronglyHappensBefore (leastMaxValue : Int) (path : List (CountingSemaphore leastMaxValue))
    (s₀ s₁ : CountingSemaphore leastMaxValue) : Prop :=
  ∃ i j : Nat, i < j ∧ path[i]? = some s₀ ∧ path[j]? = some s₁

/-- [thread.sema.cnt]/6 `\sync`: `release` strongly happens before the
invocations of `try_acquire` that observe the result of its effects, i.e.
that are executed later in the same run. -/
theorem SemaRun.release_stronglyHappensBefore {leastMaxValue : Int} {s : CountingSemaphore leastMaxValue}
    {path} (_r : SemaRun leastMaxValue s path) (s₀ s₁ : CountingSemaphore leastMaxValue)
    (i j : Nat) (hij : i < j) (hi : (s :: path)[i]? = some s₀) (hj : (s :: path)[j]? = some s₁) :
    SemaRun.stronglyHappensBefore leastMaxValue (s :: path) s₀ s₁ :=
  ⟨i, j, hij, hi, hj⟩

/-- [thread.sema.cnt]/10: `acquire()` repeatedly evaluates `try_acquire()` and,
if it fails, blocks until `counter` is greater than zero. Same loop as
`waitPred`, over an oracle `attempt : Nat → Bool` (the `k`-th `try_acquire()`
result). -/
def semaAcquire (fuel : Nat) (attempt : Nat → Bool) : Option Nat := waitPred fuel attempt

/-- [thread.sema.cnt]/10: `acquire()` returns only when `try_acquire()` has
returned `true`. -/
theorem semaAcquire_spec (fuel : Nat) (attempt : Nat → Bool) {k : Nat}
    (h : semaAcquire fuel attempt = some k) : attempt k = true ∧ ∀ m < k, attempt m = false :=
  waitPred_spec fuel attempt h

/-- `acquire()` never returns when `try_acquire()` always fails. -/
theorem semaAcquire_none (fuel : Nat) (attempt : Nat → Bool) (h : ∀ k, attempt k = false) :
    semaAcquire fuel attempt = none :=
  waitPred_none fuel attempt (fun m _ => h m)

/-- [thread.sema.cnt]/10: `acquire()`. -/
def sema_acquire (leastMaxValue : Int) :
    MemberSpec (CountingSemaphore leastMaxValue) (ThreadId × (Nat → Bool)) (Option Nat) where
  expects _ _ := True
  effects _ a _ r := semaAcquire 10 a.2 = r
  ensures _ a _ r := ∀ k, r = some k → (a.2 : Nat → Bool) k = true
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.sema.cnt]/11: `try_acquire_for` / `try_acquire_until` repeatedly
evaluate `try_acquire()` and block until `counter` is greater than zero or
the timeout expires; returns `false` iff unblocked by the timeout. -/
def semaTryAcquireUntil (fuel : Nat) (attempt : Nat → Bool) (timedOut : Nat → Bool) : Option Bool :=
  go 0 fuel
where
  go : Nat → Nat → Option Bool
    | k, 0 => if attempt k then some true else if timedOut k then some false else none
    | k, n + 1 =>
      if attempt k then some true
      else if timedOut k then some false
      else go (k + 1) n
  termination_by _ n => n
  decreasing_by simp_wf

theorem semaTryAcquireUntil_go_spec (attempt : Nat → Bool) (timedOut : Nat → Bool) (fuel k₀ : Nat)
    {b : Bool} (h : semaTryAcquireUntil.go attempt timedOut k₀ fuel = some b) :
    (b = true ∧ ∃ k, k₀ ≤ k ∧ attempt k = true ∧
        (∀ m, k₀ ≤ m → m < k → attempt m = false ∧ timedOut m = false)) ∨
      (b = false ∧ ∃ k, k₀ ≤ k ∧ timedOut k = true ∧ (∀ m, k₀ ≤ m → m ≤ k → attempt m = false) ∧
        (∀ m, k₀ ≤ m → m < k → timedOut m = false)) := by
  induction fuel generalizing k₀ b with
  | zero =>
      simp only [semaTryAcquireUntil.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst b
        exact Or.inl ⟨rfl, k₀, Nat.le_refl _, ht, fun m _ hm => absurd hm (Nat.not_lt.mpr ‹_›)⟩
      · split at h
        · rename_i htout
          rename_i ht
          rw [Option.some.injEq] at h; subst b
          refine Or.inr ⟨rfl, k₀, Nat.le_refl _, htout, fun m hm1 hm2 => ?_, fun m hm1 hm2 => ?_⟩
          · have : m = k₀ := Nat.le_antisymm hm2 hm1
            subst this; exact (by simp [ht])
          · exact absurd hm2 (Nat.not_lt.mpr hm1)
        · exact absurd h (by simp)
  | succ n ih =>
      simp only [semaTryAcquireUntil.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst b
        exact Or.inl ⟨rfl, k₀, Nat.le_refl _, ht, fun m _ hm => absurd hm (Nat.not_lt.mpr ‹_›)⟩
      · split at h
        · rename_i htout
          rename_i ht
          rw [Option.some.injEq] at h; subst b
          refine Or.inr ⟨rfl, k₀, Nat.le_refl _, htout, fun m hm1 hm2 => ?_, fun m hm1 hm2 => ?_⟩
          · have : m = k₀ := Nat.le_antisymm hm2 hm1
            subst this; exact (by simp [ht])
          · exact absurd hm2 (Nat.not_lt.mpr hm1)
        · rename_i htout
          rename_i ht
          rcases ih (k₀ + 1) h with hc | hc
          · obtain ⟨hb, k, hk, ht1, hprev⟩ := hc
            refine Or.inl ⟨hb, k, Nat.le_trans (Nat.le_succ k₀) hk, ht1, fun m hm hm' => ?_⟩
            rcases Nat.eq_or_lt_of_le hm with rfl | hlt
            · exact ⟨by simp [ht], by simp [htout]⟩
            · exact hprev m (by omega) hm'
          · obtain ⟨hb, k, hk, htout1, hprev, htprev⟩ := hc
            refine Or.inr ⟨hb, k, Nat.le_trans (Nat.le_succ k₀) hk, htout1, ?_, ?_⟩
            · intro m hm hm'
              rcases Nat.eq_or_lt_of_le hm with rfl | hlt
              · exact by simp [ht]
              · exact hprev m (by omega) hm'
            · intro m hm hm'
              rcases Nat.eq_or_lt_of_le hm with rfl | hlt
              · exact by simp [htout]
              · exact htprev m (by omega) hm'

/-- The result is `true` iff a `try_acquire()` succeeded and `false` iff the
timeout expired ([thread.sema.cnt]/11). -/
theorem semaTryAcquireUntil_spec (fuel : Nat) (attempt : Nat → Bool) (timedOut : Nat → Bool)
    {b : Bool} (h : semaTryAcquireUntil fuel attempt timedOut = some b) :
    (b = true ∧ ∃ k, attempt k = true ∧ (∀ m < k, attempt m = false ∧ timedOut m = false)) ∨
      (b = false ∧ ∃ k, timedOut k = true ∧ (∀ m ≤ k, attempt m = false) ∧
        (∀ m < k, timedOut m = false)) := by
  have hg : semaTryAcquireUntil.go attempt timedOut 0 fuel = some b := by
    simpa [semaTryAcquireUntil] using h
  rcases semaTryAcquireUntil_go_spec attempt timedOut fuel 0 hg with hc | hc
  · obtain ⟨hb, k, _, hk, hprev⟩ := hc
    exact Or.inl ⟨hb, k, hk, fun m hm => hprev m (Nat.zero_le m) hm⟩
  · obtain ⟨hb, k, _, hk, hprev, htprev⟩ := hc
    exact Or.inr ⟨hb, k, hk, fun m hm => hprev m (Nat.zero_le m) hm,
      fun m hm => htprev m (Nat.zero_le m) hm⟩

/-- [thread.sema.cnt]/11: `try_acquire_for(rel_time)` and
`try_acquire_until(abs_time)`. -/
def sema_tryAcquireUntil (leastMaxValue : Int) :
    MemberSpec (CountingSemaphore leastMaxValue) (ThreadId × (Nat → Bool) × (Nat → Bool)) (Option Bool) where
  expects _ _ := True
  effects _ a _ r := semaTryAcquireUntil 10 a.2.1 a.2.2 = r
  ensures _ _ _ _ := True
  throws := ⟨[.timeoutRelated, .systemError], mutexErrorConditions⟩

/-- [thread.sema.cnt]/11: `try_acquire_for` / `try_acquire_until` return
`false` only when unblocked by the timeout, after every earlier
`try_acquire()` failed. -/
theorem sema_tryAcquireUntil_false_iff_timeout (leastMaxValue : Int)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool))
    (s s' : CountingSemaphore leastMaxValue)
    (h : sema_tryAcquireUntil leastMaxValue |>.effects s a s' (some false)) :
    ∃ k, a.2.2 k = true ∧ (∀ m ≤ k, a.2.1 m = false) := by
  rcases semaTryAcquireUntil_spec 10 a.2.1 a.2.2 h with ⟨hb, k, hk, hprev⟩ | ⟨hb, k, hk, hprev, _⟩
  · exact absurd hb (by simp)
  · exact ⟨k, hk, hprev⟩

/-- They return `true` only when a `try_acquire()` succeeded (the counter was
decremented), after every earlier attempt failed without a timeout. -/
theorem sema_tryAcquireUntil_true_iff_acquired (leastMaxValue : Int)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool))
    (s s' : CountingSemaphore leastMaxValue)
    (h : sema_tryAcquireUntil leastMaxValue |>.effects s a s' (some true)) :
    ∃ k, a.2.1 k = true ∧ (∀ m < k, a.2.1 m = false ∧ a.2.2 m = false) := by
  rcases semaTryAcquireUntil_spec 10 a.2.1 a.2.2 h with ⟨hb, k, hk, hprev⟩ | ⟨hb, k, hk, hprev, htprev⟩
  · exact ⟨k, hk, fun m hm => hprev m hm⟩
  · exact absurd hb (by simp)

end CppStd.Threads.Part06
