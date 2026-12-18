import CppStd.Threads.Part06.Chrono

/-!
# The wait algorithms of [thread.condition.condvar] and [thread.condition.condvarany]

Every "equivalent to" code block of the condition variable members is a loop
that evaluates a predicate after each wait. The loops are made executable
here over oracles: `pred : Nat → Bool` is the value of `pred()` at its `k`-th
evaluation, `waitUntil : Nat → CVStatus` is the result of the `k`-th timed
wait, and `stopRequested : Nat → Bool` is `stoken.stop_requested()` at its
`k`-th evaluation. `fuel` bounds the number of iterations so that the functions
are total; a result of `none` means the loop has not terminated within `fuel`
iterations.
-/

namespace CppStd.Threads.Part06

/-! ## `while (!pred()) wait(lock);` -/

/-- [thread.condition.condvar]/13–14, [thread.condvarany.wait]/3: index of the
first evaluation of `pred()` that is `true` (counting from 0), if that happens
within `fuel + 1` evaluations; otherwise `none`. -/
def waitPred (fuel : Nat) (pred : Nat → Bool) : Option Nat :=
  go 0 fuel
where
  /-- `k` predicates evaluated so far; `n` iterations left. -/
  go : Nat → Nat → Option Nat
    | k, 0 => if pred k then some k else none
    | k, n + 1 => if pred k then some k else go (k + 1) n
  termination_by _ n => n
  decreasing_by simp_wf

/-- `waitPred` returns the index of the first evaluation of `pred()` that is
`true`, counting from evaluation `k₀` on; earlier evaluations are all `false`. -/
theorem waitPred_go_spec (pred : Nat → Bool) (fuel k₀ : Nat) {r : Nat}
    (h : waitPred.go pred k₀ fuel = some r) : pred r = true ∧ ∀ m, k₀ ≤ m → m < r → pred m = false := by
  induction fuel generalizing k₀ r with
  | zero =>
      simp only [waitPred.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨ht, fun m hmle hm => absurd hm (Nat.not_lt.mpr hmle)⟩
      · exact absurd h (by simp)
  | succ n ih =>
      simp only [waitPred.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨ht, fun m hmle hm => absurd hm (Nat.not_lt.mpr hmle)⟩
      · rename_i hfalse
        obtain ⟨h1, h2⟩ := ih (k₀ + 1) h
        refine ⟨h1, fun m hm mlt => ?_⟩
        rcases Nat.lt_or_eq_of_le hm with hlt | heq
        · exact h2 m (by omega) mlt
        · subst heq; simpa using hfalse

/-- [thread.condition.condvar]/13–14: after `wait(lock, pred)` returns, `pred()`
is `true`, and it was `false` at every earlier evaluation. -/
theorem waitPred_spec (fuel : Nat) (pred : Nat → Bool) {k : Nat}
    (h : waitPred fuel pred = some k) : pred k = true ∧ ∀ m < k, pred m = false :=
  ⟨(waitPred_go_spec pred fuel 0 (by simpa [waitPred] using h)).1,
    fun m hm => (waitPred_go_spec pred fuel 0 (by simpa [waitPred] using h)).2 m (Nat.zero_le m) hm⟩

/-- If `pred()` is `false` for evaluations `k₀` to `k₀ + fuel`, the loop
does not terminate within `fuel` iterations. -/
theorem waitPred_go_none (pred : Nat → Bool) (fuel k₀ : Nat)
    (h : ∀ m, k₀ ≤ m → m ≤ k₀ + fuel → pred m = false) : waitPred.go pred k₀ fuel = none := by
  induction fuel generalizing k₀ with
  | zero => simp [waitPred.go, h k₀ (Nat.le_refl _) (Nat.le_refl _)]
  | succ n ih =>
      simp only [waitPred.go, h k₀ (Nat.le_refl _) (by omega)]
      rw [ih (k₀ + 1) (fun m hm hm2 => h m (by omega) (by omega))]
      rfl

/-- If `pred()` is `false` for the first `fuel + 1` evaluations, the loop
does not terminate within `fuel` iterations. -/
theorem waitPred_none (fuel : Nat) (pred : Nat → Bool) (h : ∀ m ≤ fuel, pred m = false) :
    waitPred fuel pred = none :=
  waitPred_go_none pred fuel 0 (fun m _ hm2 => h m (by simpa using hm2))

/-- `wait(lock, pred)` performs no plain wait if `pred()` is initially true. -/
theorem waitPred_initial (pred : Nat → Bool) (h : pred 0 = true) (fuel : Nat) :
    waitPred fuel pred = some 0 := by
  cases fuel <;> simp [waitPred, waitPred.go, h]

#guard waitPred 10 (fun k => k == 3) = some 3
#guard waitPred 2 (fun k => k == 3) = none
#guard waitPred 10 (fun _ => true) = some 0

/-! ## `wait(lock, abs_time, pred)` -/

/-- [thread.condition.condvar]/25, [thread.condvarany.wait]/8:
```
while (!pred())
  if (wait_until(lock, abs_time) == cv_status::timeout)
    return pred();
return true;
```
-/
def waitUntilPred (fuel : Nat) (pred : Nat → Bool) (waitUntil : Nat → CVStatus) :
    Option Bool :=
  go 0 fuel
where
  go : Nat → Nat → Option Bool
    | k, 0 => if pred k then some true else none
    | k, n + 1 =>
      if pred k then some true
      else match waitUntil k with
        | .timeout => some (pred (k + 1))
        | .no_timeout => go (k + 1) n
  termination_by _ n => n
  decreasing_by simp_wf

/-- The result is the value of the predicate at the end of the loop. -/
theorem waitUntilPred_go_spec (pred : Nat → Bool) (w : Nat → CVStatus) (fuel k₀ : Nat) {b : Bool}
    (h : waitUntilPred.go pred w k₀ fuel = some b) : ∃ m ≥ k₀, pred m = b := by
  induction fuel generalizing k₀ b with
  | zero =>
      simp only [waitUntilPred.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, ht⟩
      · exact absurd h (by simp)
  | succ n ih =>
      simp only [waitUntilPred.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, ht⟩
      · split at h
        · rw [Option.some.injEq] at h; subst h
          exact ⟨k₀ + 1, Nat.le_add_right _ _, rfl⟩
        · obtain ⟨m, hm, hp⟩ := ih (k₀ + 1) h
          exact ⟨m, by omega, hp⟩

/-- [thread.condition.condvar]/24: the returned value indicates whether the
predicate evaluated to `true`, regardless of whether the timeout was
triggered. -/
theorem waitUntilPred_spec (fuel : Nat) (pred : Nat → Bool) (w : Nat → CVStatus) {b : Bool}
    (h : waitUntilPred fuel pred w = some b) : ∃ m, pred m = b :=
  let r := waitUntilPred_go_spec pred w fuel 0 (by simpa [waitUntilPred] using h)
  ⟨r.choose, r.choose_spec.2⟩

/-- If the predicate is never true and every wait times out, the loop
terminates after one wait with `pred()` false. -/
theorem waitUntilPred_timeout_immediately (fuel : Nat) (pred : Nat → Bool) (w : Nat → CVStatus)
    (hp : ∀ k, pred k = false) (hw : w 0 = CVStatus.timeout) : waitUntilPred (fuel + 1) pred w = some false := by
  cases fuel with
  | zero =>
      simp only [waitUntilPred, waitUntilPred.go, hp 0, hp 1]
      rw [hw]; simp
  | succ n =>
      simp only [waitUntilPred, waitUntilPred.go, hp 0, hp 1]
      rw [hw]; simp

/-- If the predicate is never true and no wait ever times out, the loop
does not terminate within `fuel` iterations. -/
theorem waitUntilPred_go_none (pred : Nat → Bool) (w : Nat → CVStatus) (fuel k₀ : Nat)
    (hp : ∀ m, k₀ ≤ m → pred m = false) (hw : ∀ k, w k = CVStatus.no_timeout) :
    waitUntilPred.go pred w k₀ fuel = none := by
  induction fuel generalizing k₀ with
  | zero => simp [waitUntilPred.go, hp k₀ (Nat.le_refl _)]
  | succ n ih =>
      simp only [waitUntilPred.go, hp k₀ (Nat.le_refl _), hw k₀]
      rw [ih (k₀ + 1) (fun m hm => hp m (Nat.le_trans (Nat.le_succ k₀) hm))]
      rfl

theorem waitUntilPred_none (fuel : Nat) (pred : Nat → Bool) (w : Nat → CVStatus)
    (hp : ∀ k, pred k = false) (hw : ∀ k, w k = CVStatus.no_timeout) : waitUntilPred fuel pred w = none :=
  waitUntilPred_go_none pred w fuel 0 (fun m _ => hp m) hw

/-- There is no blocking if `pred()` is initially `true`, even if the timeout
has already expired ([thread.condition.condvar]/28 note, [thread.condvarany.wait]/9 note). -/
theorem waitUntilPred_initial (fuel : Nat) (pred : Nat → Bool) (w : Nat → CVStatus)
    (h : pred 0 = true) : waitUntilPred fuel pred w = some true := by
  cases fuel <;> simp [waitUntilPred, waitUntilPred.go, h]

#guard waitUntilPred 10 (fun _ => false) (fun _ => .no_timeout) = none
#guard waitUntilPred 10 (fun k => k == 2) (fun _ => .no_timeout) = some true
#guard waitUntilPred 10 (fun _ => false) (fun _ => .timeout) = some false
#guard waitUntilPred 10 (fun k => k == 1) (fun k => if k == 0 then .timeout else .no_timeout) = some true

/-! ## `wait(lock, stoken, pred)` ([thread.condvarany.intwait]/2) -/

/-- [thread.condvarany.intwait]/2:
```
while (!stoken.stop_requested()) {
  if (pred())
    return true;
  wait(lock);
}
return pred();
```
-/
def waitStop (fuel : Nat) (stopRequested : Nat → Bool) (pred : Nat → Bool) : Option Bool :=
  go 0 fuel
where
  go : Nat → Nat → Option Bool
    | k, 0 => if stopRequested k then some (pred k) else none
    | k, n + 1 =>
      if stopRequested k then some (pred k)
      else if pred k then some true
      else go (k + 1) n
  termination_by _ n => n
  decreasing_by simp_wf

theorem waitStop_go_spec (stop : Nat → Bool) (pred : Nat → Bool) (fuel k₀ : Nat) {b : Bool}
    (h : waitStop.go stop pred k₀ fuel = some b) : ∃ m ≥ k₀, pred m = b := by
  induction fuel generalizing k₀ b with
  | zero =>
      simp only [waitStop.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, rfl⟩
      · exact absurd h (by simp)
  | succ n ih =>
      simp only [waitStop.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, rfl⟩
      · split at h
        · rename_i ht
          rw [Option.some.injEq] at h; subst h
          exact ⟨k₀, Nat.le_refl _, ht⟩
        · obtain ⟨m, hm, hp⟩ := ih (k₀ + 1) h
          exact ⟨m, by omega, hp⟩

/-- The result is the value of the predicate at the end, regardless of
whether there was a stop request ([thread.condvarany.intwait]/3). -/
theorem waitStop_spec (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) {b : Bool}
    (h : waitStop fuel stop pred = some b) : ∃ m, pred m = b :=
  let r := waitStop_go_spec stop pred fuel 0 (by simpa [waitStop] using h)
  ⟨r.choose, r.choose_spec.2⟩

/-- If no stop request is ever made and the predicate is never true, the
loop does not terminate within `fuel` iterations. -/
theorem waitStop_go_none (stop : Nat → Bool) (pred : Nat → Bool) (fuel k₀ : Nat)
    (hs : ∀ m, k₀ ≤ m → stop m = false) (hp : ∀ m, k₀ ≤ m → pred m = false) :
    waitStop.go stop pred k₀ fuel = none := by
  induction fuel generalizing k₀ with
  | zero => simp [waitStop.go, hs k₀ (Nat.le_refl _)]
  | succ n ih =>
      simp only [waitStop.go, hs k₀ (Nat.le_refl _), hp k₀ (Nat.le_refl _)]
      rw [ih (k₀ + 1) (fun m hm => hs m (Nat.le_trans (Nat.le_succ k₀) hm))
        (fun m hm => hp m (Nat.le_trans (Nat.le_succ k₀) hm))]
      rfl

theorem waitStop_none (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool)
    (hs : ∀ k, stop k = false) (hp : ∀ k, pred k = false) : waitStop fuel stop pred = none :=
  waitStop_go_none stop pred fuel 0 (fun m _ => hs m) (fun m _ => hp m)

/-- If a stop request has already been made, the predicate is evaluated once
and no wait is performed ([thread.condvarany.intwait]/3: "In that case the
functions return immediately"). -/
theorem waitStop_stop_immediately (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool)
    (hs : stop 0 = true) : waitStop fuel stop pred = some (pred 0) := by
  cases fuel <;> simp [waitStop, waitStop.go, hs]

/-- If no stop request is made and the predicate is initially true, the
result is `true` without any wait. -/
theorem waitStop_initial (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool)
    (hs : stop 0 = false) (hp : pred 0 = true) : waitStop (fuel + 1) stop pred = some true := by
  cases fuel with
  | zero => simp [waitStop, waitStop.go, hs, hp]
  | succ n => simp [waitStop, waitStop.go, hs, hp]

#guard waitStop 10 (fun _ => false) (fun _ => false) = none
#guard waitStop 10 (fun _ => false) (fun k => k == 2) = some true
#guard waitStop 10 (fun k => k == 2) (fun _ => false) = some false
#guard waitStop 10 (fun _ => true) (fun _ => false) = some false

/-! ## `wait(lock, stoken, abs_time, pred)` ([thread.condvarany.intwait]/5) -/

/-- [thread.condvarany.intwait]/5:
```
while (!stoken.stop_requested()) {
  if (pred())
    return true;
  if (wait_until(lock, abs_time) == cv_status::timeout)
    return pred();
}
return pred();
```
-/
def waitStopUntil (fuel : Nat) (stopRequested : Nat → Bool) (pred : Nat → Bool)
    (waitUntil : Nat → CVStatus) : Option Bool :=
  go 0 fuel
where
  go : Nat → Nat → Option Bool
    | k, 0 => if stopRequested k then some (pred k) else none
    | k, n + 1 =>
      if stopRequested k then some (pred k)
      else if pred k then some true
      else match waitUntil k with
        | .timeout => some (pred (k + 1))
        | .no_timeout => go (k + 1) n
  termination_by _ n => n
  decreasing_by simp_wf

theorem waitStopUntil_go_spec (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (fuel k₀ : Nat) {b : Bool}
    (h : waitStopUntil.go stop pred w k₀ fuel = some b) : ∃ m ≥ k₀, pred m = b := by
  induction fuel generalizing k₀ b with
  | zero =>
      simp only [waitStopUntil.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, rfl⟩
      · exact absurd h (by simp)
  | succ n ih =>
      simp only [waitStopUntil.go] at h
      split at h
      · rename_i ht
        rw [Option.some.injEq] at h; subst h
        exact ⟨k₀, Nat.le_refl _, rfl⟩
      · split at h
        · rename_i ht
          rw [Option.some.injEq] at h; subst h
          exact ⟨k₀, Nat.le_refl _, ht⟩
        · split at h
          · rw [Option.some.injEq] at h; subst h
            exact ⟨k₀ + 1, Nat.le_add_right _ _, rfl⟩
          · obtain ⟨m, hm, hp⟩ := ih (k₀ + 1) h
            exact ⟨m, by omega, hp⟩

/-- The result is the value of the predicate at the end, regardless of
whether the timeout was triggered or a stop request was made
([thread.condvarany.intwait]/7). -/
theorem waitStopUntil_spec (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    {b : Bool} (h : waitStopUntil fuel stop pred w = some b) : ∃ m, pred m = b :=
  let r := waitStopUntil_go_spec stop pred w fuel 0 (by simpa [waitStopUntil] using h)
  ⟨r.choose, r.choose_spec.2⟩

/-- If no stop request is ever made, the predicate is never true and no wait
times out, the loop does not terminate within `fuel` iterations. -/
theorem waitStopUntil_go_none (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (fuel k₀ : Nat) (hs : ∀ m, k₀ ≤ m → stop m = false) (hp : ∀ m, k₀ ≤ m → pred m = false)
    (hw : ∀ k, w k = CVStatus.no_timeout) : waitStopUntil.go stop pred w k₀ fuel = none := by
  induction fuel generalizing k₀ with
  | zero => simp [waitStopUntil.go, hs k₀ (Nat.le_refl _)]
  | succ n ih =>
      simp only [waitStopUntil.go, hs k₀ (Nat.le_refl _), hp k₀ (Nat.le_refl _), hw k₀]
      rw [ih (k₀ + 1) (fun m hm => hs m (Nat.le_trans (Nat.le_succ k₀) hm))
        (fun m hm => hp m (Nat.le_trans (Nat.le_succ k₀) hm))]
      rfl

theorem waitStopUntil_none (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (hs : ∀ k, stop k = false) (hp : ∀ k, pred k = false) (hw : ∀ k, w k = CVStatus.no_timeout) :
    waitStopUntil fuel stop pred w = none :=
  waitStopUntil_go_none stop pred w fuel 0 (fun m _ => hs m) (fun m _ => hp m) hw

/-- There is no blocking if `pred()` is initially `true`, or
`stoken.stop_requested()` was already `true` ([thread.condvarany.intwait]/6). -/
theorem waitStopUntil_initial (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (h : pred 0 = true ∨ stop 0 = true) : waitStopUntil (fuel + 1) stop pred w =
      some (if stop 0 = true then pred 0 else true) := by
  cases fuel with
  | zero =>
      simp only [waitStopUntil, waitStopUntil.go]
      by_cases hs : stop 0 = true
      · simp [hs]
      · rcases h with h | h
        · simp [hs, h]
        · exact absurd h (by simp [hs])
  | succ n =>
      simp only [waitStopUntil, waitStopUntil.go]
      by_cases hs : stop 0 = true
      · simp [hs]
      · rcases h with h | h
        · simp [hs, h]
        · exact absurd h (by simp [hs])

/-- If no stop request is made, the predicate is never true and the first
timed wait times out, the result is the predicate after that timeout. -/
theorem waitStopUntil_timeout (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (hs : stop 0 = false) (hp : pred 0 = false) (hw : w 0 = CVStatus.timeout) :
    waitStopUntil (fuel + 1) stop pred w = some (pred 1) := by
  cases fuel with
  | zero => simp only [waitStopUntil, waitStopUntil.go, hs, hp]; rw [hw]; rfl
  | succ n => simp only [waitStopUntil, waitStopUntil.go, hs, hp]; rw [hw]; rfl

/-- If a stop request is already pending, nothing is evaluated but the
predicate, once. -/
theorem waitStopUntil_stop_immediately (fuel : Nat) (stop : Nat → Bool) (pred : Nat → Bool) (w : Nat → CVStatus)
    (hs : stop 0 = true) : waitStopUntil fuel stop pred w = some (pred 0) := by
  cases fuel <;> simp [waitStopUntil, waitStopUntil.go, hs]

#guard waitStopUntil 10 (fun _ => false) (fun _ => false) (fun _ => .no_timeout) = none
#guard waitStopUntil 10 (fun _ => false) (fun k => k == 2) (fun _ => .no_timeout) = some true
#guard waitStopUntil 10 (fun k => k == 1) (fun _ => false) (fun _ => .timeout) = some false
#guard waitStopUntil 10 (fun _ => true) (fun _ => false) (fun _ => .timeout) = some false

/-! ## `wait(lock, rel_time, pred)`: `wait_until(lock, rel-to-abs(rel_time), pred)` -/

/-- [thread.condition.condvar]/31, [thread.condvarany.wait]/10:
`wait_for` with a predicate is `wait_until` with `rel-to-abs(rel_time)`. -/
def waitForPred (fuel : Nat) (now : TimePoint) (rel : Duration) (pred : Nat → Bool)
    (waitUntil : TimePoint → Nat → CVStatus) : Option Bool :=
  waitUntilPred fuel pred (waitUntil (relToAbs now rel))

theorem waitForPred_eq (fuel : Nat) (now : TimePoint) (rel : Duration) (pred : Nat → Bool)
    (waitUntil : TimePoint → Nat → CVStatus) :
    waitForPred fuel now rel pred waitUntil = waitUntilPred fuel pred (waitUntil (relToAbs now rel)) := rfl

/-- [thread.condvarany.intwait]/9: the interruptible `wait_for` is the
interruptible `wait_until` at `rel-to-abs(rel_time)`. -/
def waitStopFor (fuel : Nat) (now : TimePoint) (rel : Duration) (stop : Nat → Bool) (pred : Nat → Bool)
    (waitUntil : TimePoint → Nat → CVStatus) : Option Bool :=
  waitStopUntil fuel stop pred (waitUntil (relToAbs now rel))

end CppStd.Threads.Part06
