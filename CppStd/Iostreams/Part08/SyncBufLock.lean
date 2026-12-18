import CppStd.Iostreams.Part08.SyncBuf
import CppStd.Iostreams.Part08.Atomic

/-!
# [syncstream.syncbuf.members]/5: the lock uniquely associated with the wrapped buffer

"May call member functions of `wrapped` while holding a lock uniquely
associated with `wrapped`."

This module models that mutex: the steps of one `emit()` call (lock the
mutex of `*wrapped`, call member functions of `*wrapped`, unlock), a step
semantics in which only the holder of the mutex can call a member function
and acquire it, the consequence that two `emit()` calls on the same wrapped
buffer by different execution agents do not overlap — the unlock of one
precedes the lock of the other — and the resulting total order on the
calls, which is the `Serialization` of [syncstream.syncbuf.members]/2 whose
synchronizes-with relation is the release/acquire order of the mutex
([thread.mutex.requirements.general]).
-/

namespace CppStd.Iostreams.Part08

/-! ## The mutex -/

/-- The mutex uniquely associated with a wrapped stream buffer object
([syncstream.syncbuf.members]/5 remarks); modelled by the execution agent
holding it, if any. -/
structure SyncBufMutex where
  /-- The execution agent holding the lock, if any. -/
  holder : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- A mutex that is not held. -/
def SyncBufMutex.unlocked : SyncBufMutex := ⟨none⟩

/-- `a` holds the mutex. -/
def SyncBufMutex.holds (m : SyncBufMutex) (a : Nat) : Prop := m.holder = some a

/-- A mutex is held by at most one agent: the lock is "uniquely associated"
with the buffer and identifies a unique holder. -/
theorem SyncBufMutex.holds_unique {m : SyncBufMutex} {a b : Nat}
    (h₁ : m.holds a) (h₂ : m.holds b) : a = b := by
  unfold SyncBufMutex.holds at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Nobody holds an unlocked mutex. -/
theorem SyncBufMutex.not_holds_unlocked (a : Nat) : ¬ SyncBufMutex.unlocked.holds a := by
  unfold SyncBufMutex.holds
  exact fun h => by cases h

/-! ## The steps of one `emit()` call -/

/-- A member function of the wrapped stream buffer that `emit()` may call
([syncstream.syncbuf.members]/1). -/
inductive WrappedCall (charT : Type) where
  /-- `wrapped->sputn(s, n)`: transfer `cs`. -/
  | sputn (cs : List charT)
  /-- `wrapped->pubsync()`. -/
  | pubsync
  deriving Repr

/-- One step of an `emit()` call: acquire the lock of `*wrapped`, call a
member function of `*wrapped` while holding it, release it. -/
inductive EmitStep (charT : Type) where
  /-- Acquire the lock uniquely associated with `*wrapped`. -/
  | lock
  /-- Call a member function of `*wrapped` while holding the lock. -/
  | call (c : WrappedCall charT)
  /-- Release the lock. -/
  | unlock
  deriving Repr

/-- The steps performed by `emit()` on an object in state `s` whose
`wrapped` is not null ([syncstream.syncbuf.members]/1, /5): lock, transfer
the associated output, `pubsync()` iff a flush is pending, unlock. -/
def emitTrace (s : SyncBufState charT A) : List (EmitStep charT) :=
  EmitStep.lock :: EmitStep.call (.sputn s.associatedOutput) ::
    (if s.flushPending then [EmitStep.call .pubsync] else []) ++ [EmitStep.unlock]

/-- The first step is the acquisition of the lock. -/
theorem emitTrace_lock (s : SyncBufState charT A) : ∃ r, emitTrace s = EmitStep.lock :: r := ⟨_, rfl⟩

/-- The part of the trace before the release of the lock. -/
def emitTraceInit (s : SyncBufState charT A) : List (EmitStep charT) :=
  [EmitStep.lock, .call (.sputn s.associatedOutput)] ++
    (if s.flushPending then [EmitStep.call .pubsync] else [])

theorem emitTrace_unlock (s : SyncBufState charT A) :
    emitTrace s = emitTraceInit s ++ [EmitStep.unlock] := rfl

/-- The release of the lock occurs exactly once in the trace: it is not in
the part before it. -/
theorem unlock_not_in_init (s : SyncBufState charT A) : EmitStep.unlock ∉ emitTraceInit s := by
  cases hb : s.flushPending <;> simp [emitTraceInit, hb]

/-- The steps of the trace: the acquisition, the transfer of the associated
output, `pubsync()` iff a flush is pending, and the release. -/
theorem mem_emitTrace (x : EmitStep charT) : x ∈ emitTrace s ↔
    x = EmitStep.lock ∨ x = EmitStep.call (.sputn s.associatedOutput) ∨
      (x = EmitStep.call .pubsync ∧ s.flushPending = true) ∨ x = EmitStep.unlock := by
  cases hb : s.flushPending <;> simp [emitTrace, hb]

/-- The final element of a list ending in `u`, which occurs nowhere else,
lies nowhere before the final position. -/
theorem last_not_in_init : ∀ (r : List α) (u x : α) (pre rest : List α),
    u ∉ r → r ++ [u] = pre ++ x :: rest → x ≠ u → u ∉ pre := by
  intro r
  induction r with
  | nil =>
    intro u x pre rest hufree h hx hy
    cases pre with
    | nil => injection h with hx' _; exact hx hx'.symm
    | cons y pre' =>
      injection h with hy' hnil
      have hnil' := (List.append_eq_nil_iff.mp hnil.symm).2
      cases hnil'
  | cons y r' ih =>
    intro u x pre rest hufree h hx hy
    simp only [List.mem_cons, not_or] at hufree
    cases pre with
    | nil => simp only [List.not_mem_nil] at hy
    | cons y' pre' =>
      injection h with hyy h'
      rcases List.mem_cons.mp hy with hy' | hy'
      · rw [hyy, hy'] at hufree
        exact absurd rfl hufree.1
      · exact ih u x pre' rest hufree.2 h' hx hy'

/-- The member functions of the wrapped buffer are called strictly between
the acquisition and the release of the lock: before any call lies the
acquisition, and no release lies before it. -/
theorem emitTrace_calls_under_lock (pre rest : List (EmitStep charT)) (c : WrappedCall charT)
    (h : emitTrace s = pre ++ EmitStep.call c :: rest) :
    EmitStep.lock ∈ pre ∧ EmitStep.unlock ∉ pre := by
  have hlock : EmitStep.lock ∈ pre := by
    rcases pre with _ | ⟨y, pre'⟩
    · cases h
    · injection h with hy _; rw [← hy]; exact List.mem_cons_self
  refine ⟨hlock, ?_⟩
  rw [emitTrace_unlock s] at h
  exact last_not_in_init (emitTraceInit s) EmitStep.unlock (EmitStep.call c) pre rest
    (unlock_not_in_init s) h (by simp)

/-! ## Step semantics: only the holder calls, only one holder -/

/-- One step of an `emit()` call by agent `a` on the mutex in state `h`
(`none`: not held). Fails (yields `none`) when the step is not allowed:
acquiring a held mutex, or calling/releasing without holding it. -/
def step (h : Option Nat) (a : Nat) (st : EmitStep charT) : Option (Option Nat) :=
  match st with
  | .lock => if h = none then some (some a) else none
  | .call _ => if h = some a then some h else none
  | .unlock => if h = some a then some none else none

/-- Acquiring a free mutex succeeds and makes the caller the holder. -/
theorem step_lock_free (charT : Type) (a : Nat) :
    step (charT := charT) none a EmitStep.lock = some (some a) := by
  simp [step]

/-- Acquiring a mutex that is held fails, even for its holder: the lock of a
`basic_syncbuf` is not acquired recursively. -/
theorem step_lock_held (charT : Type) (a b : Nat) :
    step (charT := charT) (some b) a EmitStep.lock = none := by
  simp [step]

/-- Calling a member function of the wrapped buffer is possible only for the
holder, and leaves the lock held. -/
theorem step_call_iff (h : Option Nat) (a : Nat) (c : WrappedCall charT) :
    step h a (EmitStep.call c) = some h' ↔ h = some a ∧ h' = h := by
  by_cases ha : h = some a
  · simp [step, ha, eq_comm]
  · simp [step, ha]

/-- Releasing is possible only for the holder, and frees the mutex. -/
theorem step_unlock_iff (charT : Type) (h : Option Nat) (a : Nat) :
    step h a (EmitStep.unlock : EmitStep charT) = some h' ↔ h = some a ∧ h' = none := by
  by_cases ha : h = some a
  · simp [step, ha, eq_comm]
  · simp [step, ha]

/-- A schedule: interleaved steps, each tagged with the `emit()` call
(`EmitEvent`) that performs it. -/
abbrev Schedule (charT : Type) := List (EmitEvent charT × EmitStep charT)

/-- Execute a schedule from mutex state `h`; `none` if some step is not
allowed. -/
def run : Option Nat → Schedule charT → Option (Option Nat)
  | h, [] => some h
  | h, (e, st) :: ss =>
    match step h e.agent st with
    | some h' => run h' ss
    | none => none

theorem run_nil (charT : Type) (h : Option Nat) : run (charT := charT) h [] = some h := rfl

theorem run_cons_ok {h h' : Option Nat} {e : EmitEvent charT} {st : EmitStep charT}
    {ss : Schedule charT} (hstep : step h e.agent st = some h') :
    run h ((e, st) :: ss) = run h' ss := by
  simp only [run, hstep]

theorem run_cons_fail {h : Option Nat} {e : EmitEvent charT} {st : EmitStep charT}
    {ss : Schedule charT} (hstep : step h e.agent st = none) :
    run h ((e, st) :: ss) = none := by
  simp only [run, hstep]

/-- An executable schedule splits at any point. -/
theorem run_append (h : Option Nat) (l₁ l₂ : Schedule charT) {h₂ : Option Nat}
    (hr : run h (l₁ ++ l₂) = some h₂) : ∃ h₁, run h l₁ = some h₁ ∧ run h₁ l₂ = some h₂ := by
  induction l₁ generalizing h with
  | nil => exact ⟨h, run_nil charT h, hr⟩
  | cons x l₁ ih =>
    obtain ⟨e, st⟩ := x
    rw [List.cons_append] at hr
    cases hs : step h e.agent st with
    | none => rw [run_cons_fail hs] at hr; simp at hr
    | some h' =>
      rw [run_cons_ok hs] at hr
      obtain ⟨h₁, h₁l, h₁r⟩ := ih h' hr
      exact ⟨h₁, by rw [run_cons_ok hs]; exact h₁l, h₁r⟩

/-- Acquiring the lock as a whole step sequence succeeds exactly when the
mutex is free, and the caller then holds it. -/
theorem run_lock (charT : Type) (h h₁ : Option Nat) (e : EmitEvent charT)
    (hr : run h [(e, EmitStep.lock)] = some h₁) : h = none ∧ h₁ = some e.agent := by
  cases h with
  | none =>
    rw [run_cons_ok (step_lock_free charT e.agent), run_nil charT] at hr
    exact ⟨rfl, Option.some.inj hr.symm⟩
  | some b =>
    rw [run_cons_fail (step_lock_held charT e.agent b)] at hr
    simp at hr

/-- A call to a member function of the wrapped buffer in an executable
schedule is made by the holder of the mutex: the lock is held while the
member functions are called ([syncstream.syncbuf.members]/5). -/
theorem call_under_lock (ss pre rest : Schedule charT) (e : EmitEvent charT) (c : WrappedCall charT)
    (hdecomp : ss = pre ++ (e, EmitStep.call c) :: rest) {h' : Option Nat}
    (hr : run none ss = some h') : ∃ h₀, run none pre = some h₀ ∧ h₀ = some e.agent := by
  rw [hdecomp] at hr
  obtain ⟨h₀, h₀pre, h₀rest⟩ := run_append none pre _ hr
  obtain ⟨h₁, h₁step, _⟩ := run_append h₀ [(e, EmitStep.call c)] _ h₀rest
  cases hs : step h₀ e.agent (EmitStep.call c) with
  | none => rw [run_cons_fail hs] at h₁step; simp at h₁step
  | some h₁' =>
    rw [run_cons_ok hs] at h₁step
    obtain ⟨hcall, _⟩ := (step_call_iff h₀ e.agent c).mp hs
    exact ⟨h₀, h₀pre, hcall⟩

/-- While the mutex is held by `a`, an executable suffix either still has `a`
as holder, or contains a release by `a` — no other agent can acquire the
mutex in between. -/
theorem holder_retained (a : Nat) (mid : Schedule charT) {h₂ : Option Nat}
    (hm : run (some a) mid = some h₂) :
    h₂ = some a ∨ ∃ m₁ x m₂, mid = m₁ ++ (x, EmitStep.unlock) :: m₂ ∧ x.agent = a := by
  induction mid generalizing h₂ with
  | nil => exact Or.inl (Option.some.inj hm.symm)
  | cons head mid ih =>
    obtain ⟨x, st⟩ := head
    cases st with
    | lock =>
      rw [run_cons_fail (step_lock_held charT x.agent a)] at hm; simp at hm
    | call c =>
      cases hs : step (some a) x.agent (EmitStep.call c) with
      | none => rw [run_cons_fail hs] at hm; simp at hm
      | some h₁ =>
        rw [run_cons_ok hs] at hm
        obtain ⟨hcall, rfl⟩ := (step_call_iff (some a) x.agent c).mp hs
        rcases ih hm with h₂eq | ⟨m₁, x', m₂, hm, hxa⟩
        · exact Or.inl h₂eq
        · exact Or.inr ⟨(x, EmitStep.call c) :: m₁, x', m₂, by simp [hm], hxa⟩
    | unlock =>
      cases hs : step (some a) x.agent EmitStep.unlock with
      | none => rw [run_cons_fail hs] at hm; simp at hm
      | some h₁ =>
        rw [run_cons_ok hs] at hm
        obtain ⟨hcall, -⟩ := (step_unlock_iff charT (some a) x.agent).mp hs
        exact Or.inr ⟨[], x, mid, rfl, (Option.some.inj hcall).symm⟩

/-- Mutual exclusion ([syncstream.syncbuf.members]/5): in an executable
schedule, if the lock acquisitions of two `emit()` calls by different
execution agents are ordered, the first agent releases the mutex in
between — the second acquisition would otherwise fail. -/
theorem lock_exclusion (ss : Schedule charT) {h' : Option Nat} (hr : run none ss = some h')
    (pre mid rest : Schedule charT) (e₁ e₂ : EmitEvent charT)
    (hdecomp : ss = pre ++ ((e₁, EmitStep.lock) :: (mid ++ ((e₂, EmitStep.lock) :: rest)) : Schedule charT))
    :
    ∃ m₁ x m₂, mid = m₁ ++ (x, EmitStep.unlock) :: m₂ ∧ x.agent = e₁.agent := by
  rw [hdecomp] at hr
  obtain ⟨h₀, h₀pre, h₀rest⟩ := run_append none pre _ hr
  obtain ⟨h₁, h₁lock, h₁rest⟩ := run_append h₀ [(e₁, EmitStep.lock)] _ h₀rest
  obtain ⟨rfl, rfl⟩ := run_lock charT h₀ h₁ e₁ h₁lock
  obtain ⟨h₂, h₂mid, h₂rest⟩ := run_append (charT := charT) (some e₁.agent) mid _ h₁rest
  rcases holder_retained e₁.agent mid h₂mid with rfl | ⟨m₁, x, m₂, hm, hxa⟩
  · rw [run_cons_fail (step_lock_held charT e₂.agent e₁.agent)] at h₂rest
    simp at h₂rest
  · exact ⟨m₁, x, m₂, hm, hxa⟩

/-! ## Positions of the steps in a schedule -/

/-- The index of the first entry of agent `a` whose step satisfies `p`. -/
def posOf (a : Nat) (p : EmitStep charT → Bool) : Schedule charT → Option Nat
  | [] => none
  | x :: ss => if x.1.agent == a && p x.2 then some 0 else (posOf a p ss).map (· + 1)

theorem posOf_cons_zero {a : Nat} {p : EmitStep charT → Bool} {x : EmitEvent charT × EmitStep charT}
    {ss : Schedule charT} (h : (x.1.agent == a && p x.2) = true) : posOf a p (x :: ss) = some 0 := by
  show (if (x.1.agent == a && p x.2) = true then some 0 else (posOf a p ss).map (· + 1)) = some 0
  rw [h]
  rfl

theorem posOf_cons_succ {a : Nat} {p : EmitStep charT → Bool}
    {x : EmitEvent charT × EmitStep charT} {ss : Schedule charT}
    (h : (x.1.agent == a && p x.2) = false) : posOf a p (x :: ss) = (posOf a p ss).map (· + 1) := by
  show (if (x.1.agent == a && p x.2) = true then some 0 else (posOf a p ss).map (· + 1)) =
    (posOf a p ss).map (· + 1)
  rw [h]
  rfl

/-- The entry found by `posOf` is at that index and has the required agent
and step. -/
theorem posOf_getElem? : ∀ (ss : Schedule charT) (a : Nat) (p : EmitStep charT → Bool) (n : Nat),
    posOf a p ss = some n → ∃ x, ss[n]? = some x ∧ x.1.agent = a ∧ p x.2 = true := by
  intro ss
  induction ss with
  | nil => intro a p n h; simp [posOf] at h
  | cons x ss ih =>
    intro a p n h
    by_cases hx : x.1.agent == a && p x.2
    · rw [posOf_cons_zero hx] at h
      have hn : n = 0 := Option.some.inj h.symm
      subst hn
      refine ⟨x, rfl, ?_, ?_⟩
      · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hx).1
      · exact of_decide_eq_true (by simpa using (Bool.and_eq_true_iff.mp hx).2)
-- SCRATCH
    · rw [posOf_cons_succ (by simpa using hx)] at h
      obtain ⟨m, hm, hmn⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨y, hy, hya, hyp⟩ := ih a p m hm
      refine ⟨y, ?_, hya, hyp⟩
      rw [← hmn, List.getElem?_cons_succ]
      exact hy

/-- The first occurrence is at most the index of any occurrence. -/
theorem posOf_le_occurrence : ∀ (l₁ : Schedule charT) (ss : Schedule charT) (a : Nat)
    (p : EmitStep charT → Bool) (x : EmitEvent charT × EmitStep charT) (n : Nat),
    posOf a p (l₁ ++ (x :: ss : Schedule charT)) = some n → x.1.agent = a → p x.2 = true →
    n ≤ l₁.length := by
  intro l₁
  induction l₁ with
  | nil =>
    intro ss a p x n h hxa hpx
    rw [List.nil_append, posOf_cons_zero (by simp [hxa, hpx])] at h
    have : n = 0 := Option.some.inj h.symm
    omega
  | cons y l₁ ih =>
    intro ss a p x n h hxa hpx
    rw [List.cons_append] at h
    by_cases hy : y.1.agent == a && p y.2
    · rw [posOf_cons_zero hy] at h; have : n = 0 := Option.some.inj h.symm; omega
    · have hy' : (y.1.agent == a && p y.2) = false := by simpa using hy
      rw [posOf_cons_succ hy'] at h
      obtain ⟨m, hm, hmn⟩ := Option.map_eq_some_iff.mp h
      have := ih ss a p x m hm hxa hpx
      simp only [List.length_cons]
      omega

/-- The first occurrence of a step of agent `a` satisfying `p` is at most
the index of any such step. -/
theorem posOf_le_of_getElem? : ∀ (ss : Schedule charT) (a : Nat) (p : EmitStep charT → Bool) (n : Nat)
    (x : EmitEvent charT × EmitStep charT), ss[n]? = some x → x.1.agent = a → p x.2 = true →
    ∀ k, posOf a p ss = some k → k ≤ n := by
  intro ss
  induction ss with
  | nil => intro a p n x h; cases n <;> simp at h
  | cons y ss ih =>
    intro a p n x h hxa hp k hk
    cases n with
    | zero =>
      rw [List.getElem?_cons_zero] at h
      have hxy : y = x := Option.some.inj h
      subst hxy
      rw [posOf_cons_zero (by simp [hxa, hp])] at hk
      have : k = 0 := Option.some.inj hk.symm
      omega
    | succ n =>
      rw [List.getElem?_cons_succ] at h
      by_cases hy : (y.1.agent == a && p y.2) = true
      · rw [posOf_cons_zero hy] at hk
        have : k = 0 := Option.some.inj hk.symm
        omega
      · rw [posOf_cons_succ (by simpa using hy)] at hk
        obtain ⟨k', hk', hkn⟩ := Option.map_eq_some_iff.mp hk
        have := ih a p n x h hxa hp k' hk'
        omega

/-- Splitting a list at an index. -/
theorem getElem?_split : ∀ (ss : Schedule charT) (n : Nat) (x : EmitEvent charT × EmitStep charT),
    ss[n]? = some x → ∃ l₁ l₂, ss = l₁ ++ x :: l₂ ∧ l₁.length = n := by
  intro ss
  induction ss with
  | nil => intro n x h; cases n <;> simp at h
  | cons y ss ih =>
    intro n x h
    cases n with
    | zero =>
      rw [List.getElem?_cons_zero] at h
      exact ⟨[], ss, by simp [Option.some.inj h], rfl⟩
    | succ n =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨l₁, l₂, hdecomp, hlen⟩ := ih n x h
      exact ⟨y :: l₁, l₂, by simp [hdecomp], by simp [hlen]⟩

/-- An entry at an index beyond a prefix lies in the suffix. -/
theorem getElem?_beyond : ∀ (l₁ : Schedule charT) (x : EmitEvent charT × EmitStep charT)
    (l₂ : Schedule charT) (n : Nat) (y : EmitEvent charT × EmitStep charT),
    (l₁ ++ (x :: l₂ : Schedule charT))[n]? = some y → l₁.length < n →
    ∃ j, n = l₁.length + 1 + j ∧ l₂[j]? = some y := by
  intro l₁
  induction l₁ with
  | nil =>
    intro x l₂ n y h hlt
    cases n with
    | zero => simp at hlt
    | succ n =>
      rw [List.nil_append, List.getElem?_cons_succ] at h
      refine ⟨n, ?_, h⟩
      show n + 1 = List.length [] + 1 + n
      rw [List.length_nil]
      omega
  | cons z l₁ ih =>
    intro x l₂ n y h hlt
    cases n with
    | zero => simp at hlt
    | succ n =>
      rw [List.cons_append] at h
      rw [List.getElem?_cons_succ] at h
      rw [List.length_cons] at hlt
      obtain ⟨j, hj, hy⟩ := ih x l₂ n y h (by omega)
      refine ⟨j, ?_, hy⟩
      rw [List.length_cons]
      omega

/-- Entry at an index of a concatenation with a known prefix length. -/
theorem getElem?_at_prefix (l₁ : Schedule charT) (x : EmitEvent charT × EmitStep charT)
    (l₂ : Schedule charT) : (l₁ ++ x :: l₂)[l₁.length]? = some x := by
  induction l₁ with
  | nil => rfl
  | cons y l₁ ih =>
    show (l₁ ++ (x :: l₂ : Schedule charT))[l₁.length]? = some x
    exact ih

/-! ## Executions of a set of `emit()` calls on one wrapped buffer -/

/-- Predicate "is the acquisition step". -/
def isLock : EmitStep charT → Bool
  | .lock => true
  | _ => false

/-- Predicate "is the release step". -/
def isUnlock : EmitStep charT → Bool
  | .unlock => true
  | _ => false

/-- An execution of a set `es` of `emit()` calls transferring to the same
wrapped stream buffer, as a schedule `ss`: each call has its lock step
before its unlock step, each agent makes at most one of the calls, every
step belongs to one of the calls, and the acquisition order is consistent
with "happens before" as the memory model guarantees for a mutex
([intro.races], [thread.mutex.requirements.general]). -/
structure LockedOrder (hb : HappensBefore charT) (ss : Schedule charT)
    (es : List (EmitEvent charT)) : Type where
  /-- The schedule runs from the unlocked state to the unlocked state. -/
  executable : run none ss = some none
  /-- The wrapped stream buffer object of all the calls. -/
  buffer : StreamBufId
  /-- Every step belongs to one of the calls, all to the same buffer. -/
  events : ∀ x ∈ ss, x.1 ∈ es ∧ x.1.buf = buffer
  /-- Each execution agent makes at most one of these calls. -/
  oneCallPerAgent : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.agent = e₂.agent → e₁ = e₂
  /-- Each call acquires the lock before releasing it. -/
  bracketed : ∀ e ∈ es, ∃ n m, posOf e.agent isLock ss = some n ∧
    posOf e.agent isUnlock ss = some m ∧ n < m
  /-- The acquisition order is consistent with "happens before". -/
  consistent : ∀ e₁ ∈ es, ∀ e₂ ∈ es, hb.rel e₁ e₂ → ∀ n m,
    posOf e₁.agent isLock ss = some n → posOf e₂.agent isLock ss = some m → n < m

namespace LockedOrder

variable {charT : Type} {hb : HappensBefore charT} {ss : Schedule charT}
    {es : List (EmitEvent charT)} (O : LockedOrder hb ss es)

/-- The index of the acquisition of the mutex by `e`'s agent in a schedule. -/
def lockPos (sched : Schedule charT) (e : EmitEvent charT) : Nat :=
  (posOf e.agent isLock sched).getD sched.length

/-- The index of the release of the mutex by `e`'s agent in a schedule. -/
def unlockPos (sched : Schedule charT) (e : EmitEvent charT) : Nat :=
  (posOf e.agent isUnlock sched).getD sched.length

theorem lockPos_eq (O : LockedOrder hb ss es) {e : EmitEvent charT} (he : e ∈ es) :
    ∃ n, posOf e.agent isLock ss = some n ∧ lockPos ss e = n := by
  obtain ⟨n, m, hn, _, _⟩ := O.bracketed e he
  exact ⟨n, hn, by simp [lockPos, hn]⟩

theorem unlockPos_eq (O : LockedOrder hb ss es) {e : EmitEvent charT} (he : e ∈ es) :
    ∃ m, posOf e.agent isUnlock ss = some m ∧ unlockPos ss e = m := by
  obtain ⟨n, m, _, hm, _⟩ := O.bracketed e he
  exact ⟨m, hm, by simp [unlockPos, hm]⟩

/-- Each call releases the mutex after acquiring it. -/
theorem lock_before_unlock (O : LockedOrder hb ss es) {e : EmitEvent charT} (he : e ∈ es) :
    lockPos ss e < unlockPos ss e := by
  obtain ⟨n, m, hn, hm, hlt⟩ := O.bracketed e he
  simp only [lockPos, unlockPos, hn, hm, Option.getD_some]
  exact hlt

/-- The step at the acquisition index is the acquisition by `e`'s agent,
hence by `e` itself. -/
theorem entry_at_lockPos (O : LockedOrder hb ss es) {e : EmitEvent charT} (he : e ∈ es) :
    ss[lockPos ss e]? = some (e, EmitStep.lock) := by
  obtain ⟨n, hn, hnpos⟩ := lockPos_eq O he
  rw [hnpos]
  obtain ⟨x, hx, hxa, his⟩ := posOf_getElem? ss e.agent isLock n hn
  have hmem : x ∈ ss := by
    obtain ⟨l₁, l₂, hd, _⟩ := getElem?_split ss n x hx
    rw [hd]
    simp
  have hxe : x.1 = e := O.oneCallPerAgent x.1 (O.events x hmem).1 e he hxa
  obtain ⟨e', st⟩ := x
  cases st with
  | lock => rw [hx]; have hxe' : e' = e := hxe; simp only [hxe']
  | call c => cases his
  | unlock => cases his

/-- Distinct calls have distinct acquisition indices. -/
theorem lockPos_injective (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es) (hpos : lockPos ss e₁ = lockPos ss e₂) : e₁ = e₂ := by
  have h₁' := entry_at_lockPos O h₁
  have h₂' := entry_at_lockPos O h₂
  rw [hpos] at h₁'
  exact (congrArg Prod.fst (Option.some.inj (h₂'.symm.trans h₁'))).symm

/-- Mutual exclusion: for two distinct calls, the release of one precedes
the acquisition of the other. -/
theorem no_overlap (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es) (hne : e₁ ≠ e₂) :
    unlockPos ss e₁ < lockPos ss e₂ ∨ unlockPos ss e₂ < lockPos ss e₁ := by
  have aux : ∀ e₁ e₂ : EmitEvent charT, e₁ ∈ es → e₂ ∈ es → e₁ ≠ e₂ →
      lockPos ss e₁ < lockPos ss e₂ → unlockPos ss e₁ < lockPos ss e₂ := by
    intro e₁ e₂ h₁ h₂ hne hlt
    obtain ⟨n₁, hn₁, hnpos₁⟩ := lockPos_eq O h₁
    obtain ⟨n₂, hn₂, hnpos₂⟩ := lockPos_eq O h₂
    obtain ⟨x, hx, hxa, his⟩ := posOf_getElem? ss e₁.agent isLock n₁ hn₁
    obtain ⟨l₁, l₂, hd, hlen⟩ := getElem?_split ss n₁ x hx
    have hmem : x ∈ ss := by rw [hd]; simp
    have hxe : x.1 = e₁ := O.oneCallPerAgent x.1 (O.events x hmem).1 e₁ h₁ hxa
    obtain ⟨e₁', st₁⟩ := x
    have hst : st₁ = EmitStep.lock := by
      cases st₁ with
      | lock => rfl
      | call c => cases his
      | unlock => cases his
    subst hst
    have hxe' : e₁' = e₁ := hxe
    simp only [hxe'] at hd
    obtain ⟨y, hy, hya, hisy⟩ := posOf_getElem? ss e₂.agent isLock n₂ hn₂
    rw [hd] at hy
    obtain ⟨j, hj, hyl⟩ := getElem?_beyond l₁ (e₁, EmitStep.lock) l₂ n₂ y hy (by omega)
    obtain ⟨l₃, l₄, hd₂, hlen₃⟩ := getElem?_split l₂ j y hyl
    have hye : y.1 = e₂ := by
      have hmem : y ∈ ss := by rw [hd, hd₂]; simp
      exact O.oneCallPerAgent y.1 (O.events y hmem).1 e₂ h₂ hya
    obtain ⟨e₂', st₂⟩ := y
    have hst₂ : st₂ = EmitStep.lock := by
      cases st₂ with
      | lock => rfl
      | call c => cases hisy
      | unlock => cases hisy
    subst hst₂
    have hye' : e₂' = e₂ := hye
    simp only [hye'] at hd₂
    obtain ⟨m₁, z, m₂, hm, hza⟩ := lock_exclusion ss O.executable l₁ l₃ l₄ e₁ e₂
      (by rw [hd, hd₂])
    have hze : z = e₁ := by
      have hmem : (z, EmitStep.unlock) ∈ ss := by rw [hd, hd₂, hm]; simp
      exact O.oneCallPerAgent z (O.events _ hmem).1 e₁ h₁ hza
    rw [hze] at hm
    -- the release of `e₁` lies strictly between its acquisition and the
    -- acquisition of `e₂`
    have hsplit : ss = (l₁ ++ (e₁, EmitStep.lock) :: m₁) ++
        ((e₁, EmitStep.unlock) :: (m₂ ++ ((e₂, EmitStep.lock) :: l₄)) : Schedule charT) := by
      rw [hd, hd₂, hm,
        List.append_assoc m₁ ((e₁, EmitStep.unlock) :: m₂) ((e₂, EmitStep.lock) :: l₄),
        List.cons_append,
        List.append_assoc l₁ ((e₁, EmitStep.lock) :: m₁)
          ((e₁, EmitStep.unlock) :: (m₂ ++ ((e₂, EmitStep.lock) :: l₄))),
        List.cons_append]
    have hidx : ss[n₁ + 1 + m₁.length]? = some (e₁, EmitStep.unlock) := by
      rw [hsplit]
      have hlen' : n₁ + 1 + m₁.length = (l₁ ++ (e₁, EmitStep.lock) :: m₁).length := by
        rw [List.length_append, List.length_cons, hlen]
        omega
      rw [hlen']
      exact getElem?_at_prefix _ _ _
    obtain ⟨m, hm', hmpos⟩ := unlockPos_eq O h₁
    have hle := posOf_le_of_getElem? ss e₁.agent isUnlock (n₁ + 1 + m₁.length) (e₁, EmitStep.unlock)
      hidx rfl rfl m hm'
    have hn₂ : n₂ = n₁ + 1 + l₃.length := by rw [hlen₃, hj, hlen]
    have hlenm : l₃.length = m₁.length + 1 + m₂.length := by
      rw [hm, List.length_append, List.length_cons]
      omega
    omega
  rcases Nat.lt_trichotomy (lockPos ss e₁) (lockPos ss e₂) with h | h | h
  · exact Or.inl (aux e₁ e₂ h₁ h₂ hne h)
  · exact absurd (lockPos_injective O h₁ h₂ h) hne
  · exact Or.inr (aux e₂ e₁ h₂ h₁ (fun h => hne h.symm) h)

/-- `e₁` synchronizes with `e₂`: same buffer, and the release of the mutex by
`e₁` precedes its acquisition by `e₂` — a release synchronizes with a
subsequent acquisition ([thread.mutex.requirements.general]). -/
def synchronizesWith (sched : Schedule charT) (e₁ e₂ : EmitEvent charT) : Prop :=
  e₁.buf = e₂.buf ∧ unlockPos sched e₁ < lockPos sched e₂

/-- An entry at an index of the schedule is in the schedule. -/
theorem mem_of_getElem? {n : Nat} {x : EmitEvent charT × EmitStep charT} (h : ss[n]? = some x) :
    x ∈ ss := by
  obtain ⟨l₁, l₂, hd, _⟩ := getElem?_split ss n x h
  rw [hd]
  simp

/-- Both calls transfer to the same wrapped buffer. -/
theorem same_buffer (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es) :
    e₁.buf = e₂.buf :=
  ((O.events (e₁, EmitStep.lock) (mem_of_getElem? (entry_at_lockPos O h₁))).2).trans
    ((O.events (e₂, EmitStep.lock) (mem_of_getElem? (entry_at_lockPos O h₂))).2).symm

/-- Two distinct calls on the same buffer are ordered: one synchronizes
with the other. -/
theorem synchronizesWith_of_ne (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es)
    (hne : e₁ ≠ e₂) : synchronizesWith ss e₁ e₂ ∨ synchronizesWith ss e₂ e₁ := by
  have hb := same_buffer O h₁ h₂
  rcases no_overlap O h₁ h₂ hne with h | h
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨hb.symm, h⟩

/-- Synchronization is irreflexive. -/
theorem synchronizesWith_irrefl (O : LockedOrder hb ss es) (e : EmitEvent charT) (he : e ∈ es) :
    ¬ synchronizesWith ss e e :=
  fun ⟨_, h⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_of_lt (lock_before_unlock O he)))

/-- Synchronization is asymmetric. -/
theorem synchronizesWith_asymm (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es)
    (h : synchronizesWith ss e₁ e₂) : ¬ synchronizesWith ss e₂ e₁ :=
  fun h' => by
    have h₁' := lock_before_unlock O h₁
    have h₂' := lock_before_unlock O h₂
    have hlt := h.2
    have hlt' := h'.2
    omega

/-- Synchronization is transitive. -/
theorem synchronizesWith_trans (O : LockedOrder hb ss es) {e₁ e₂ e₃ : EmitEvent charT} (h₂ : e₂ ∈ es)
    (h₁₂ : synchronizesWith ss e₁ e₂) (h₂₃ : synchronizesWith ss e₂ e₃) :
    synchronizesWith ss e₁ e₃ :=
  ⟨h₁₂.1.trans h₂₃.1, by
    have h₂' := lock_before_unlock O h₂
    have hlt := h₁₂.2
    have hlt' := h₂₃.2
    omega⟩

/-- The acquisition order of the mutex is a `Serialization` of the calls
([syncstream.syncbuf.members]/2): total (distinct calls have distinct
positions), consistent with "happens before", and the position increases
along synchronization. -/
def toSerialization : Serialization hb es where
  pos := lockPos ss
  injective := fun e₁ h₁ e₂ h₂ _ hpos => lockPos_injective O h₁ h₂ hpos
  consistent := fun e₁ h₁ e₂ h₂ hrel => by
    obtain ⟨n, hn, hnpos⟩ := lockPos_eq O h₁
    obtain ⟨m, hm, hnpos₂⟩ := lockPos_eq O h₂
    rw [hnpos, hnpos₂]
    exact O.consistent e₁ h₁ e₂ h₂ hrel n m hn hm

/-- The `synchronizesWith` relation induced by the serialization is implied
by the mutex order: if `e₁` releases before `e₂` acquires, `e₁` precedes
`e₂`. -/
theorem synchronizesWith_of_lock (O : LockedOrder hb ss es) {e₁ e₂ : EmitEvent charT} (h₁ : e₁ ∈ es)
    (h₂ : e₂ ∈ es)
    (h : synchronizesWith ss e₁ e₂) : toSerialization O |>.synchronizesWith e₁ e₂ := by
  refine ⟨h.1, ?_⟩
  have h₁' := lock_before_unlock O h₁
  have hlt := h.2
  exact Nat.lt_of_lt_of_le h₁' (Nat.le_of_lt hlt)

end LockedOrder

/-! ## Checks -/

/-- A two-character event by agent 7 and a one by agent 8. -/
def ev7 : EmitEvent Char := ⟨7, 3, ['a', 'b']⟩
def ev8 : EmitEvent Char := ⟨8, 3, ['c']⟩

/-- The steps of one `emit()` with a pending flush run from unlocked to
unlocked. -/
example : run none [ (ev7, .lock), (ev7, .call (.sputn ['a', 'b'])), (ev7, .call .pubsync),
    (ev7, .unlock) ] = some none := by decide

/-- A state of a wrapped stream buffer with no pending flush. -/
def stNoFlush : SyncBufState Char Unit :=
  { wrapped := some 3, emitOnSync := false, internal := ['a', 'b'], flushPending := false, alloc := () }

/-- A state of a wrapped stream buffer with a pending flush. -/
def stFlush : SyncBufState Char Unit :=
  { wrapped := some 3, internal := ['a'], flushPending := true, alloc := () }

/-- The trace of a state with no pending flush has no `pubsync` step. -/
example : emitTrace stNoFlush = [.lock, .call (.sputn ['a', 'b']), .unlock] := by rfl

/-- The trace of a state with a pending flush calls `pubsync`. -/
example : emitTrace stFlush = [.lock, .call (.sputn ['a']), .call .pubsync, .unlock] := by rfl

/-- Another agent cannot acquire the mutex while it is held. -/
example : run none [ (ev7, .lock), (ev8, .lock) ] = none := by decide

/-- Another agent cannot call the wrapped buffer without holding the lock. -/
example : run none [ (ev7, .lock), (ev8, .call .pubsync) ] = none := by decide

/-- The holder can call member functions of the wrapped buffer. -/
example : run none [ (ev7, .lock), (ev7, .call .pubsync) ] = some (some 7) := by decide

/-- Overlapping critical sections are not executable. -/
example : run none [ (ev7, .lock), (ev7, .call (.sputn ['a', 'b'])), (ev8, .lock),
    (ev7, .unlock), (ev8, .unlock) ] = none := by decide

/-- Sequential critical sections are. -/
example : run none [ (ev7, .lock), (ev7, .call (.sputn ['a', 'b'])), (ev7, .unlock),
    (ev8, .lock), (ev8, .call (.sputn ['c'])), (ev8, .unlock) ] = some none := by decide

/-- Positions of the first lock and unlock of agent 8 in that schedule. -/
example : posOf 7 isLock [ (ev7, .lock), (ev7, .unlock), (ev8, .lock), (ev8, .unlock) ] = some 0
    ∧ posOf 8 isUnlock [ (ev7, .lock), (ev7, .unlock), (ev8, .lock), (ev8, .unlock) ] = some 3 := by
  decide

end CppStd.Iostreams.Part08
