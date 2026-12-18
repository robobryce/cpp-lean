import CppStd.Threads.Part05.Locks
/-!
# Generic locking algorithms ([thread.lock.algorithm]): the sequence of calls

`try_lock(L1&, L2&, L3&...)` and `lock(L1&, L2&, L3&...)` are specified
through the sequence of `lock()`, `try_lock()` and `unlock()` calls the
implementation makes on the arguments. The sequence of `try_lock` is fixed by
the draft; the sequence of `lock` is unspecified but must avoid deadlock.
Here the calls are recorded as a `List LockCall`, the try-and-back-off
algorithm (named in the note of [thread.lock.algorithm]/5) is modelled as a
round of `try_lock()` calls followed, when some call failed, by the
`unlock()` of every argument that succeeded, and it is shown to make no
call that can block while it holds an argument (so it cannot be part of a
deadlock), to end a failed round holding nothing, and to release every lock
it holds when a call throws.
-/

namespace CppStd.Threads.Part05

/-- A call made by a generic locking algorithm on the argument at index
`i` ([thread.lock.algorithm]/2, /5). -/
inductive LockCall where
  /-- `Li.lock()` returned. -/
  | lock (i : Nat)
  /-- `Li.try_lock()` returned `obtained`. -/
  | tryLock (i : Nat) (obtained : Bool)
  /-- `Li.try_lock()` threw an exception. -/
  | tryLockThrows (i : Nat)
  /-- `Li.lock()` threw an exception. -/
  | lockThrows (i : Nat)
  /-- `Li.unlock()` was called. -/
  | unlock (i : Nat)
  deriving DecidableEq, Repr

/-- The index of the argument operated on. -/
def LockCall.index : LockCall → Nat
  | lock i | tryLock i _ | tryLockThrows i | lockThrows i | unlock i => i

/-- Whether the call is a `lock()` call (returned or threw). -/
def LockCall.isLock : LockCall → Bool
  | lock _ | lockThrows _ => true
  | _ => false

/-- Whether the call is a `try_lock()` call (returned or threw). -/
def LockCall.isTryLock : LockCall → Bool
  | tryLock _ _ | tryLockThrows _ => true
  | _ => false

/-- Whether the call is an `unlock()` call. -/
def LockCall.isUnlock : LockCall → Bool
  | unlock _ => true
  | _ => false

/-- Every recorded call is a call to `lock()`, `try_lock()` or `unlock()`
on one argument ([thread.lock.algorithm]/5: Effects). -/
theorem LockCall.isLockOrTryOrUnlock (c : LockCall) :
    c.isLock = true ∨ c.isTryLock = true ∨ c.isUnlock = true := by
  cases c <;> simp [isLock, isTryLock, isUnlock]

/-! ## The set of arguments held by the algorithm -/

/-- The arguments the algorithm holds after a call, given the arguments it
held before: `lock()` and a successful `try_lock()` add their argument,
`unlock()` removes it; a failed or throwing call changes nothing. -/
def LockCall.heldAfter (acc : List Nat) : LockCall → List Nat
  | lock i => i :: acc
  | tryLock i true => i :: acc
  | tryLock _ false => acc
  | tryLockThrows _ | lockThrows _ => acc
  | unlock i => acc.filter (fun j => j != i)

/-- The arguments held after a sequence of calls. -/
def heldThrough : List LockCall → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc => heldThrough cs (c.heldAfter acc)

/-- `heldThrough` over a concatenation runs the parts in order. -/
theorem heldThrough_append (a b : List LockCall) (acc : List Nat) :
    heldThrough (a ++ b) acc = heldThrough b (heldThrough a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append, heldThrough, ih]

/-- `heldThrough` of a single call. -/
theorem heldThrough_single (c : LockCall) (acc : List Nat) : heldThrough [c] acc = c.heldAfter acc := rfl

/-- A deadlock-free call sequence: the algorithm never makes a call that
can block, i.e. a `lock()`, while it holds an argument (so a thread
running it never waits while holding a lock, and cannot be part of a cycle
of waiting threads; note of [thread.lock.algorithm]/5). -/
def NoBlockingWhileHolding : List LockCall → List Nat → Prop
  | [], acc => heldThrough [] acc = acc
  | c :: cs, acc => (c.isLock = true → acc = []) ∧ NoBlockingWhileHolding cs (c.heldAfter acc)

/-! ## The `try_lock()` phase and the `unlock()` phase of a round -/

/-- The recorded `try_lock()` calls on the arguments `i, i+1, ...` with
their results. -/
def tryCallsFrom (i : Nat) : List Bool → List LockCall
  | [] => []
  | r :: rs => LockCall.tryLock i r :: tryCallsFrom (i + 1) rs

/-- The recorded `unlock()` calls for the arguments `i, i+1, ...` whose
recorded result is `true`. -/
def unlockCallsFrom (i : Nat) : List Bool → List LockCall
  | [] => []
  | r :: rs => (if r then [LockCall.unlock i] else []) ++ unlockCallsFrom (i + 1) rs

theorem heldAfter_tryLock (i : Nat) (r : Bool) (acc : List Nat) :
    (LockCall.tryLock i r).heldAfter acc = (if r then [i] else []) ++ acc := by
  cases r <;> simp [LockCall.heldAfter]

theorem heldAfter_unlock (i : Nat) (acc : List Nat) :
    (LockCall.unlock i).heldAfter acc = acc.filter (fun j => j != i) := rfl

/-- A call of the `try_lock()` phase is a `try_lock()` call on one of the
arguments; a call of the `unlock()` phase is an `unlock()` call. -/
theorem mem_tryCallsFrom {i : Nat} {rs : List Bool} {c : LockCall} (h : c ∈ tryCallsFrom i rs) :
    ∃ j r, c = LockCall.tryLock j r := by
  induction rs generalizing i with
  | nil => exact absurd h (by simp [tryCallsFrom])
  | cons r rs ih =>
    rcases List.mem_cons.mp h with heq | h'
    · exact ⟨i, r, heq⟩
    · obtain ⟨j, r', hc⟩ := ih (i := i + 1) h'
      exact ⟨j, r', hc⟩

/-- Every call of the `try_lock()` phase operates on an argument in
`i, ..., i + rs.length - 1`. -/
theorem tryCallsFrom_range {i : Nat} {rs : List Bool} {c : LockCall} (h : c ∈ tryCallsFrom i rs) :
    c.index < i + rs.length := by
  induction rs generalizing i with
  | nil => exact absurd h (by simp [tryCallsFrom])
  | cons r rs ih =>
    rcases List.mem_cons.mp h with heq | h'
    · subst heq; simp [LockCall.index]
    · have := ih (i := i + 1) h'
      simp only [List.length_cons]
      omega

theorem mem_unlockCallsFrom {i : Nat} {rs : List Bool} {c : LockCall} (h : c ∈ unlockCallsFrom i rs) :
    ∃ j, c = LockCall.unlock j := by
  induction rs generalizing i with
  | nil => exact absurd h (by simp [unlockCallsFrom])
  | cons r rs ih =>
    rw [unlockCallsFrom, List.mem_append] at h
    cases r with
    | true =>
      rcases h with h | h
      · simp only [ite_true, List.mem_singleton] at h
        exact ⟨i, h⟩
      · obtain ⟨j, hc⟩ := ih (i := i + 1) h
        exact ⟨j, hc⟩
    | false =>
      rcases h with h | h
      · simp at h
      · obtain ⟨j, hc⟩ := ih (i := i + 1) h
        exact ⟨j, hc⟩

/-- Every argument held after the `try_lock()` phase is either held before
or is an argument whose `try_lock()` returned `true`. -/
theorem mem_heldThrough_tryCallsFrom (rs : List Bool) : ∀ (i : Nat) (acc : List Nat) (j : Nat),
    j ∈ heldThrough (tryCallsFrom i rs) acc →
    j ∈ acc ∨ ∃ k, j = i + k ∧ rs[k]? = some true := by
  induction rs with
  | nil => intro i acc j hj; exact Or.inl hj
  | cons r rs ih =>
    intro i acc j
    rw [tryCallsFrom, heldThrough, heldAfter_tryLock]
    intro hj
    by_cases hr : r = true
    · subst hr
      simp only [ite_true, List.singleton_append] at hj
      rcases ih (i + 1) (i :: acc) j hj with h | ⟨k, hk, hg⟩
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr ⟨0, by omega, rfl⟩
        · exact Or.inl h
      · exact Or.inr ⟨k + 1, by omega, by simpa using hg⟩
    · rw [ite_eq_right hr] at hj
      rcases ih (i + 1) acc j hj with h | ⟨k, hk, hg⟩
      · exact Or.inl h
      · exact Or.inr ⟨k + 1, by omega, by simpa using hg⟩

/-- After the `unlock()` phase every argument that was held because its
`try_lock()` returned `true` is released. -/
theorem heldThrough_unlockCallsFrom (rs : List Bool) : ∀ (i : Nat) (acc : List Nat),
    (∀ j ∈ acc, ∃ k, j = i + k ∧ rs[k]? = some true) →
    heldThrough (unlockCallsFrom i rs) acc = [] := by
  induction rs with
  | nil =>
    intro i acc h
    cases acc with
    | nil => rfl
    | cons j js =>
      obtain ⟨k, _, hg⟩ := h j List.mem_cons_self
      simp at hg
  | cons r rs ih =>
    intro i acc h
    rw [unlockCallsFrom]
    by_cases hr : r = true
    · subst hr
      simp only [ite_true]
      rw [List.singleton_append, heldThrough, heldAfter_unlock]
      refine ih (i + 1) (acc.filter (fun j => j != i)) ?_
      intro j hj
      rw [List.mem_filter] at hj
      obtain ⟨hj', hne⟩ := hj
      have hne' : j ≠ i := by
        intro heq
        rw [heq] at hne
        simp at hne
      obtain ⟨k, hk, hg⟩ := h j hj'
      cases k with
      | zero => exact absurd (show j = i by omega) hne'
      | succ k => exact ⟨k, by omega, by simpa using hg⟩
    · rw [ite_eq_right hr]
      refine ih (i + 1) acc ?_
      intro j hj
      obtain ⟨k, hk, hg⟩ := h j hj
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
        exact absurd hg hr
      | succ k => exact ⟨k, by omega, by simpa using hg⟩

/-- The `try_lock()` phase over arguments whose `try_lock()` all return
`true` ends holding exactly those arguments. -/
theorem heldThrough_tryCallsFrom_all_true (rs : List Bool) (h : rs.all (fun r => r) = true) :
    ∀ (i : Nat) (acc : List Nat),
      heldThrough (tryCallsFrom i rs) acc = (List.range' i rs.length).reverse ++ acc := by
  induction rs with
  | nil => intro i acc; simp [tryCallsFrom, heldThrough]
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hr, hrs⟩ := h
    subst hr
    intro i acc
    rw [tryCallsFrom, heldThrough, heldAfter_tryLock]
    simp only [ite_true, List.singleton_append]
    rw [ih hrs (i + 1) (i :: acc), List.length_cons, List.range'_succ, List.reverse_cons,
      List.append_assoc]
    rfl

/-! ## Try-and-back-off -/

/-- One round of the try-and-back-off algorithm (note of
[thread.lock.algorithm]/5): `try_lock()` on every argument in order; if some
call returned `false`, `unlock()` every argument whose call returned
`true`, so that the round can be retried from a state with no argument
held. -/
def backoffRound (results : List Bool) : List LockCall :=
  tryCallsFrom 0 results ++ if results.all (fun r => r) then [] else unlockCallsFrom 0 results

/-- If every `try_lock()` of a round succeeds, the round makes no
`unlock()` call and ends holding every argument. -/
theorem backoffRound_all_true (results : List Bool) (h : results.all (fun r => r) = true) :
    backoffRound results = tryCallsFrom 0 results ∧
      heldThrough (backoffRound results) [] = (List.range' 0 results.length).reverse := by
  rw [backoffRound, ite_eq_left h, List.append_nil, heldThrough_tryCallsFrom_all_true results h 0 [],
    List.append_nil]
  exact ⟨rfl, rfl⟩

/-- If some `try_lock()` of a round fails, the round ends holding no
argument: every successful call is followed by an `unlock()` of its
argument. -/
theorem backoffRound_some_false (results : List Bool) (h : ¬ results.all (fun r => r)) :
    heldThrough (backoffRound results) [] = [] := by
  rw [backoffRound, ite_eq_right h, heldThrough_append]
  refine heldThrough_unlockCallsFrom results 0 _ ?_
  intro j hj
  rcases mem_heldThrough_tryCallsFrom results 0 [] j hj with h' | ⟨k, hk, hg⟩
  · exact absurd h' (by simp)
  · exact ⟨k, hk, hg⟩

/-- Every call of a round of try-and-back-off is a `try_lock()` or an
`unlock()` call on an argument. -/
theorem backoffRound_calls (results : List Bool) : ∀ c ∈ backoffRound results,
    (c.isTryLock = true ∨ c.isUnlock = true) ∧ c.isLock = false := by
  intro c hc
  rw [backoffRound, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨j, r, rfl⟩ := mem_tryCallsFrom hc
    simp [LockCall.isTryLock, LockCall.isUnlock, LockCall.isLock]
  · by_cases h : results.all (fun r => r) = true
    · rw [ite_eq_left h] at hc; exact absurd hc (by simp)
    · rw [ite_eq_right h] at hc
      obtain ⟨j, rfl⟩ := mem_unlockCallsFrom hc
      simp [LockCall.isTryLock, LockCall.isUnlock, LockCall.isLock]

/-- A sequence without `lock()` calls never blocks while holding an
argument. -/
theorem NoBlockingWhileHolding.of_noLock {cs : List LockCall} (h : ∀ c ∈ cs, c.isLock = false) :
    ∀ acc, NoBlockingWhileHolding cs acc := by
  induction cs with
  | nil => intro acc; simp only [NoBlockingWhileHolding, heldThrough]
  | cons c cs ih =>
    intro acc
    have hc := h c List.mem_cons_self
    rw [NoBlockingWhileHolding]
    refine ⟨fun hl => absurd (Bool.eq_false_iff.mp hc hl) (by simp),
      ih (fun d hd => h d (List.mem_cons_of_mem _ hd)) _⟩

/-- A round of try-and-back-off never blocks while holding an argument:
it makes no `lock()` call at all, only `try_lock()` (which never blocks)
and `unlock()` calls. -/
theorem backoffRound_noBlockingWhileHolding (results : List Bool) :
    NoBlockingWhileHolding (backoffRound results) [] :=
  NoBlockingWhileHolding.of_noLock (fun c hc => (backoffRound_calls results c hc).2) []

/-- A round in which the `try_lock()` of argument `i` throws an exception:
the calls before it are recorded with their results, the throwing call is
recorded, and `unlock()` is called for every argument whose `try_lock()`
had returned `true` ([thread.lock.algorithm]/5: "If a call to lock() or
try_lock() throws an exception, unlock() is called for any argument that had
been locked"). -/
def backoffRoundThrow (i : Nat) (results : List Bool) : List LockCall :=
  (tryCallsFrom 0 (results.take i) ++ [LockCall.tryLockThrows i]) ++ unlockCallsFrom 0 (results.take i)

/-- After a round whose `try_lock()` on argument `i` threw, the algorithm
holds no argument: every argument it had locked is unlocked. -/
theorem backoffRoundThrow_holds_none (i : Nat) (results : List Bool) :
    heldThrough (backoffRoundThrow i results) [] = [] := by
  rw [backoffRoundThrow, heldThrough_append, heldThrough_append]
  simp only [heldThrough_single, LockCall.heldAfter]
  refine heldThrough_unlockCallsFrom (results.take i) 0 _ ?_
  intro j hj
  rcases mem_heldThrough_tryCallsFrom (results.take i) 0 [] j hj with h' | ⟨k, hk, hg⟩
  · exact absurd h' (by simp)
  · exact ⟨k, hk, hg⟩

/-- A throwing round records exactly one throwing call, at argument `i`,
and otherwise only `try_lock()` calls on arguments before `i` and
`unlock()` calls. -/
theorem backoffRoundThrow_calls (i : Nat) (results : List Bool) :
    ∀ c ∈ backoffRoundThrow i results,
      c.isLock = false ∧ (c.isTryLock = true → c.index ≤ i ∧ (c.index = i → c = LockCall.tryLockThrows i)) := by
  intro c hc
  rw [backoffRoundThrow, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨j, r, rfl⟩ := mem_tryCallsFrom hc
      have hlt : j < 0 + (results.take i).length := tryCallsFrom_range (i := 0) hc
      have hle := List.length_take_le i results
      exact ⟨by simp [LockCall.isLock], fun _ =>
        ⟨show j ≤ i by omega, fun heq => by have hji : j = i := heq; omega⟩⟩
    · rw [List.mem_singleton] at hc
      subst hc
      exact ⟨by simp [LockCall.isLock], fun _ => ⟨by simp [LockCall.index], fun _ => rfl⟩⟩
  · obtain ⟨j, rfl⟩ := mem_unlockCallsFrom hc
    simp [LockCall.isTryLock, LockCall.isLock]

end CppStd.Threads.Part05
