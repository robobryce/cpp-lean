import CppStd.Exec.Part04.ScopeConcepts

/-!
# [exec.counting.scopes] Counting scopes: `simple_counting_scope` and `counting_scope`
-/

namespace CppStd.Exec.Part04

/-! ### Exposition-only entities ([exec.counting.scopes.general]/3) -/

/-- `scope-state-type` ([exec.counting.scopes.general]/3). -/
inductive ScopeState where
  /-- `unused`. -/
  | unused
  /-- `open`. -/
  | open
  /-- `closed`. -/
  | closed
  /-- `open-and-joining`. -/
  | openAndJoining
  /-- `closed-and-joining`. -/
  | closedAndJoining
  /-- `unused-and-closed`. -/
  | unusedAndClosed
  /-- `joined`. -/
  | joined
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only tag `scope-join-t`. -/
inductive ScopeJoinTag where
  /-- `scope-join-t{}`. -/
  | mk
  deriving Repr, DecidableEq, Inhabited

/-- The abstract state of a `simple_counting_scope` ([exec.scope.simple.counting.general]/1)
or a `counting_scope` ([exec.scope.counting]/1): the count of associations, the
state, and the join operation states registered with the scope. Recommended
([exec.counting.scopes.general]/2): implementations should store the state and
the count in a way that avoids data races; the transitions below are the
atomic steps such an implementation performs. -/
structure CountingScope where
  /-- `count`. -/
  count : Nat
  /-- `state`. -/
  state : ScopeState
  /-- Operation states registered by `start-join-sender`, on which `complete()`
  is called when the scope joins. -/
  registered : List Nat
  deriving Repr, DecidableEq

/-- A newly constructed scope is `unused` with count `0`
([exec.simple.counting.ctor]/1). -/
def CountingScope.fresh : CountingScope := ⟨0, .unused, []⟩

theorem CountingScope.fresh_count : CountingScope.fresh.count = 0 := rfl
theorem CountingScope.fresh_state : CountingScope.fresh.state = .unused := rfl

/-! ### Members of `simple_counting_scope` ([exec.simple.counting.mem]) -/

/-- `try-associate()` ([exec.simple.counting.mem]/4-6, [exec.scope.counting]/5-6): if `count` equals
`max_associations`, no effects; otherwise, if `state` is `unused`, increments
`count` and changes `state` to `open`; if `open` or `open-and-joining`,
increments `count`; otherwise, no effects. Returns an engaged association
(`true`) iff `count` was incremented. -/
def CountingScope.tryAssociate (maxAssociations : Nat) (s : CountingScope) :
    CountingScope × Bool :=
  match s.state with
  | .unused =>
    if s.count = maxAssociations then (s, false) else (⟨s.count + 1, .open, s.registered⟩, true)
  | .open | .openAndJoining =>
    if s.count = maxAssociations then (s, false) else (⟨s.count + 1, s.state, s.registered⟩, true)
  | _ => (s, false)

/-- `disassociate()` ([exec.simple.counting.mem]/7-8): expects `count > 0`;
decrements `count`, and if `count` is zero afterwards while `state` is
`open-and-joining` or `closed-and-joining`, changes `state` to `joined` and
calls `complete()` on every registered operation state. The returned list is
the list of states to complete. -/
def CountingScope.disassociate (s : CountingScope) : CountingScope × List Nat :=
  if s.count - 1 = 0 ∧ (s.state = .openAndJoining ∨ s.state = .closedAndJoining) then
    (⟨0, .joined, []⟩, s.registered)
  else (⟨s.count - 1, s.state, s.registered⟩, [])

/-- `close()` ([exec.simple.counting.mem]/2): `unused` → `unused-and-closed`,
`open` → `closed`, `open-and-joining` → `closed-and-joining`; otherwise no effects. -/
def CountingScope.close (s : CountingScope) : CountingScope :=
  match s.state with
  | .unused => { s with state := .unusedAndClosed }
  | .open => { s with state := .closed }
  | .openAndJoining => { s with state := .closedAndJoining }
  | _ => s

/-- `start-join-sender<State>(st)` ([exec.simple.counting.mem]/9): if `count`
is zero, changes `state` to `joined` and returns `true`; otherwise, if `state`
is `open` or `open-and-joining`, changes `state` to `open-and-joining`,
registers `st` and returns `false`; if `closed` or `closed-and-joining`,
changes `state` to `closed-and-joining`, registers `st` and returns `false`.
In `unused-and-closed` with a positive count (unreachable when the scope's
invariants hold) the transition of [exec.counting.scopes.general]/1 to
`closed-and-joining` is used; the remaining states have no effect. -/
def CountingScope.startJoinSender (st : Nat) (s : CountingScope) : Bool × CountingScope :=
  if s.count = 0 then (true, { s with state := .joined })
  else
    match s.state with
    | .open | .openAndJoining => (false, { s with state := .openAndJoining, registered := st :: s.registered })
    | .closed | .closedAndJoining | .unusedAndClosed =>
      (false, { s with state := .closedAndJoining, registered := st :: s.registered })
    | _ => (false, s)

/-- `~simple_counting_scope()` ([exec.simple.counting.ctor]/2): invokes
`terminate` if `state` is not one of `joined`, `unused` or `unused-and-closed`;
otherwise has no effects. -/
def CountingScope.destructorTerminates (s : CountingScope) : Bool :=
  !(s.state = .joined ∨ s.state = .unused ∨ s.state = .unusedAndClosed)

/-- Destruction in a joinable (quiescent) state does not terminate. -/
theorem CountingScope.destructor_ok_joined : CountingScope.destructorTerminates ⟨n, .joined, r⟩ = false := by
  simp [CountingScope.destructorTerminates]

theorem CountingScope.destructor_ok_unused : CountingScope.destructorTerminates ⟨n, .unused, r⟩ = false := by
  simp [CountingScope.destructorTerminates]

theorem CountingScope.destructor_ok_unusedAndClosed :
    CountingScope.destructorTerminates ⟨n, .unusedAndClosed, r⟩ = false := by
  simp [CountingScope.destructorTerminates]

/-- Destruction while open or joining terminates. -/
theorem CountingScope.destructor_terminates_open :
    CountingScope.destructorTerminates ⟨n, .open, r⟩ = true := by
  simp [CountingScope.destructorTerminates]

theorem CountingScope.destructor_terminates_joining :
    CountingScope.destructorTerminates ⟨n, s, r⟩ = true → s ≠ .unused ∧ s ≠ .joined ∧ s ≠ .unusedAndClosed := by
  intro h
  simp only [CountingScope.destructorTerminates, Bool.not_eq_true'] at h
  have h' : ¬ (s = ScopeState.joined ∨ s = .unused ∨ s = .unusedAndClosed) := by
    simpa using h
  rw [not_or, not_or] at h'
  exact ⟨h'.2.1, h'.1, h'.2.2⟩

/-! ### Properties of the members -/

/-- `close()` ([exec.simple.counting.mem]/2-3): any subsequent call to
`try-associate()` on `*this` returns a disengaged association. -/
theorem CountingScope.tryAssociate_after_close (maxAssociations : Nat) (s : CountingScope) :
    (s.close.tryAssociate maxAssociations).2 = false := by
  cases s with
  | mk c st r =>
    cases st <;> simp only [CountingScope.close, CountingScope.tryAssociate] <;>
      cases h : c = maxAssociations <;> simp [h]

/-- `close()` does not change `count`. -/
theorem CountingScope.close_count (s : CountingScope) : s.close.count = s.count := by
  cases s with
  | mk c st r => cases st <;> simp [CountingScope.close]

/-- `try-associate()` succeeds exactly when the count is incremented. -/
theorem CountingScope.tryAssociate_engaged_iff_increment (maxAssociations : Nat) (s : CountingScope) :
    (s.tryAssociate maxAssociations).2 = true ↔ (s.tryAssociate maxAssociations).1.count = s.count + 1 := by
  cases s with
  | mk c st r =>
    cases st <;> simp [CountingScope.tryAssociate] <;> split <;> simp_all

/-- `try-associate()` never decreases the count. -/
theorem CountingScope.tryAssociate_count_ge (maxAssociations : Nat) (s : CountingScope) :
    s.count ≤ (s.tryAssociate maxAssociations).1.count := by
  cases s with
  | mk c st r =>
    cases st <;> simp only [CountingScope.tryAssociate] <;> first | omega | (split <;> simp <;> omega)

/-- `try-associate()` on an `unused` scope opens it. -/
theorem CountingScope.tryAssociate_unused (maxAssociations : Nat) (c : Nat) (r : List Nat)
    (h : c ≠ maxAssociations) :
    (⟨c, .unused, r⟩ : CountingScope).tryAssociate maxAssociations = (⟨c + 1, .open, r⟩, true) := by
  simp [CountingScope.tryAssociate, h]

/-- `try-associate()` on an `open` scope keeps it open. -/
theorem CountingScope.tryAssociate_open (maxAssociations : Nat) (c : Nat) (r : List Nat)
    (h : c ≠ maxAssociations) :
    (⟨c, .open, r⟩ : CountingScope).tryAssociate maxAssociations = (⟨c + 1, .open, r⟩, true) := by
  simp [CountingScope.tryAssociate, h]

/-- `try-associate()` on a closed scope has no effect. -/
theorem CountingScope.tryAssociate_closed (maxAssociations : Nat) (c : Nat) (r : List Nat) :
    ((⟨c, .closed, r⟩ : CountingScope).tryAssociate maxAssociations) = (⟨c, .closed, r⟩, false) := by
  simp [CountingScope.tryAssociate]

/-- `disassociate()` under its precondition decrements the count. -/
theorem CountingScope.disassociate_precondition (c : Nat) (_h : c > 0) (st : ScopeState) (r : List Nat) :
    (⟨c, st, r⟩ : CountingScope).disassociate.1.count = c - 1 := by
  simp only [CountingScope.disassociate]
  split
  · simp; omega
  · rfl

/-- When the count drops to zero in a joining state the scope joins and every
registered state is completed. -/
theorem CountingScope.disassociate_joins (st : ScopeState) (hst : st = .openAndJoining ∨ st = .closedAndJoining)
    (r : List Nat) :
    (⟨1, st, r⟩ : CountingScope).disassociate = (⟨0, .joined, []⟩, r) := by
  simp only [CountingScope.disassociate, hst]
  rfl

/-- While the count stays positive nothing is completed. -/
theorem CountingScope.disassociate_no_complete (c : Nat) (h : c > 1) (st : ScopeState) (r : List Nat) :
    (⟨c, st, r⟩ : CountingScope).disassociate = (⟨c - 1, st, r⟩, []) := by
  simp only [CountingScope.disassociate]
  split
  · omega
  · rfl

/-- In a non-joining state, dropping to zero does not join. -/
theorem CountingScope.disassociate_zero_not_joining (st : ScopeState)
    (hst : st ≠ .openAndJoining ∧ st ≠ .closedAndJoining) (r : List Nat) :
    (⟨1, st, r⟩ : CountingScope).disassociate = (⟨0, st, r⟩, []) := by
  simp only [CountingScope.disassociate]
  split
  · rename_i hc
    exact absurd hc.2 (by
      intro h
      rcases h with h | h
      · exact hst.1 h
      · exact hst.2 h)
  · rfl

/-- `start-join-sender` with no associations completes inline: the scope joins. -/
theorem CountingScope.startJoinSender_zero (st : Nat) (s : ScopeState) (r : List Nat) :
    (⟨0, s, r⟩ : CountingScope).startJoinSender st = (true, ⟨0, .joined, r⟩) := by
  simp [CountingScope.startJoinSender]

/-- `start-join-sender` on an open scope with associations registers and joins later. -/
theorem CountingScope.startJoinSender_open (st : Nat) (c : Nat) (h : c > 0) (r : List Nat) :
    (⟨c, .open, r⟩ : CountingScope).startJoinSender st = (false, ⟨c, .openAndJoining, st :: r⟩) := by
  rw [CountingScope.startJoinSender]
  simp [Nat.ne_of_gt h]

theorem CountingScope.startJoinSender_closed (st : Nat) (c : Nat) (h : c > 0) (r : List Nat) :
    (⟨c, .closed, r⟩ : CountingScope).startJoinSender st = (false, ⟨c, .closedAndJoining, st :: r⟩) := by
  rw [CountingScope.startJoinSender]
  simp [Nat.ne_of_gt h]

/-- `start-join-sender` never changes the count. -/
theorem CountingScope.startJoinSender_count (st : Nat) (s : CountingScope) :
    (s.startJoinSender st).2.count = s.count := by
  cases s with
  | mk c st' r =>
    cases st' <;> simp [CountingScope.startJoinSender] <;> split <;> rfl

/-- A full scope admits no new association. -/
theorem CountingScope.tryAssociate_full (s : CountingScope) (h : s.count = maxAssociations) :
    s.tryAssociate maxAssociations = (s, false) := by
  simp only [CountingScope.tryAssociate, h, ite_true]
  cases s.state <;> rfl

/-! ### The state transitions of [exec.counting.scopes.general]/1 -/

/-- The transitions the draft lists for a counting scope's lifetime. -/
inductive ScopeTransition : ScopeState → ScopeState → Prop where
  /-- Newly constructed: `unused`. -/
  | unused : ScopeTransition .unused .unused
  /-- `tkn.try_associate()` in `unused`: `open`. -/
  | open : ScopeTransition .unused .open
  /-- `op` started in `unused` or `open`: `open-and-joining`. -/
  | openAndJoining_unused : ScopeTransition .unused .openAndJoining
  | openAndJoining_open : ScopeTransition .open .openAndJoining
  /-- `close()` in `open`: `closed`. -/
  | closed : ScopeTransition .open .closed
  /-- `close()` in `unused`: `unused-and-closed`. -/
  | unusedAndClosed : ScopeTransition .unused .unusedAndClosed
  /-- `close()` in `open-and-joining`, or `op` started in `closed` or
  `unused-and-closed`: `closed-and-joining`. -/
  | closedAndJoining_openAndJoining : ScopeTransition .openAndJoining .closedAndJoining
  | closedAndJoining_closed : ScopeTransition .closed .closedAndJoining
  | closedAndJoining_unusedAndClosed : ScopeTransition .unusedAndClosed .closedAndJoining
  /-- Count drops to zero in `open-and-joining` or `closed-and-joining`: `joined`. -/
  | joined_openAndJoining : ScopeTransition .openAndJoining .joined
  | joined_closedAndJoining : ScopeTransition .closedAndJoining .joined

/-- Each listed transition is realized by the corresponding member. -/
theorem transitions_realized :
    (∃ s : CountingScope, s.state = .unused ∧ (s.tryAssociate 5).1.state = .open) ∧
    (∃ s : CountingScope, s.state = .open ∧ (s.startJoinSender 0).2.state = .openAndJoining) ∧
    (∃ s : CountingScope, s.state = .open ∧ s.close.state = .closed) ∧
    (∃ s : CountingScope, s.state = .unused ∧ s.close.state = .unusedAndClosed) ∧
    (∃ s : CountingScope, s.state = .openAndJoining ∧ s.close.state = .closedAndJoining) ∧
    (∃ s : CountingScope, s.state = .closed ∧ (s.startJoinSender 0).2.state = .closedAndJoining) ∧
    (∃ s : CountingScope, s.state = .unusedAndClosed ∧ (s.startJoinSender 0).2.state = .closedAndJoining) ∧
    (∃ s : CountingScope, s.state = .openAndJoining ∧ s.disassociate.1.state = .joined) ∧
    (∃ s : CountingScope, s.state = .closedAndJoining ∧ s.disassociate.1.state = .joined) := by
  refine ⟨⟨⟨0, .unused, []⟩, rfl, ?_⟩, ⟨⟨1, .open, []⟩, rfl, ?_⟩, ⟨⟨0, .open, []⟩, rfl, ?_⟩,
    ⟨⟨0, .unused, []⟩, rfl, ?_⟩, ⟨⟨1, .openAndJoining, []⟩, rfl, ?_⟩,
    ⟨⟨1, .closed, []⟩, rfl, ?_⟩, ⟨⟨1, .unusedAndClosed, []⟩, rfl, ?_⟩,
    ⟨⟨1, .openAndJoining, []⟩, rfl, ?_⟩, ⟨⟨1, .closedAndJoining, []⟩, rfl, ?_⟩⟩
  · rw [CountingScope.tryAssociate_unused 5 0 [] (by decide)]
  · rw [CountingScope.startJoinSender_open 0 1 (by omega) []]
  · rw [CountingScope.close]
  · rw [CountingScope.close]
  · rw [CountingScope.close]
  · rw [CountingScope.startJoinSender_closed 0 1 (by omega) []]
  · rw [CountingScope.startJoinSender]
    simp
  · rw [CountingScope.disassociate_joins .openAndJoining (Or.inl rfl) []]
  · rw [CountingScope.disassociate_joins .closedAndJoining (Or.inr rfl) []]

/-! ### Atomicity ([exec.scope.simple.counting.general]/1) -/

/-- The operations of a counting scope that behave as atomic operations. -/
inductive ScopeOp where
  /-- `try-associate()`. -/
  | tryAssociate
  /-- `disassociate()`. -/
  | disassociate
  /-- `close()`. -/
  | close
  /-- `start-join-sender(st)`. -/
  | startJoin (st : Nat)
  deriving Repr, DecidableEq

/-- One atomic step. -/
def CountingScope.step (maxAssociations : Nat) (s : CountingScope) : ScopeOp → CountingScope
  | .tryAssociate => (s.tryAssociate maxAssociations).1
  | .disassociate => s.disassociate.1
  | .close => s.close
  | .startJoin st => (s.startJoinSender st).2

/-- A sequence of atomic operations, applied in order. -/
def CountingScope.run (maxAssociations : Nat) (ops : List ScopeOp) (s : CountingScope) :
    CountingScope :=
  ops.foldl (fun s op => s.step maxAssociations op) s

/-- The operations on a single scope appear to occur in a single total order:
the result of a run depends only on the order of the operations. -/
theorem CountingScope.run_append (maxAssociations : Nat) (ops ops' : List ScopeOp)
    (s : CountingScope) :
    s.run maxAssociations (ops ++ ops') = (s.run maxAssociations ops).run maxAssociations ops' := by
  simp only [CountingScope.run]
  induction ops generalizing s with
  | nil => rfl
  | cons a t ih => rw [List.cons_append]; exact ih _

/-! ### Invariants of reachable scopes -/

/-- Scopes reachable from a fresh one by atomic operations. -/
inductive Reachable (maxAssociations : Nat) : CountingScope → Prop where
  /-- A newly constructed scope. -/
  | fresh : Reachable maxAssociations .fresh
  /-- `try-associate()`. -/
  | tryAssociate : Reachable maxAssociations s → Reachable maxAssociations ((s.tryAssociate maxAssociations).1)
  /-- `disassociate()`. -/
  | disassociate : Reachable maxAssociations s → Reachable maxAssociations s.disassociate.1
  /-- `close()`. -/
  | close : Reachable maxAssociations s → Reachable maxAssociations s.close
  /-- `start-join-sender`. -/
  | startJoin : Reachable maxAssociations s → ∀ st, Reachable maxAssociations (s.startJoinSender st).2

/-- A run over a trace is a reachable state whenever the start is reachable. -/
theorem Reachable.run {maxAssociations : Nat} {s : CountingScope} (h : Reachable maxAssociations s)
    (ops : List ScopeOp) : Reachable maxAssociations (s.run maxAssociations ops) := by
  simp only [CountingScope.run]
  induction ops generalizing s with
  | nil => exact h
  | cons a t ih =>
    refine ih ?_
    cases a with
    | tryAssociate => exact h.tryAssociate
    | disassociate => exact h.disassociate
    | close => exact h.close
    | startJoin st => exact h.startJoin st

/-- The quiescent states: no associations can be alive. -/
def ScopeState.quiescent (s : ScopeState) : Bool :=
  s = .unused || s = .unusedAndClosed || s = .joined

theorem ScopeState.quiescent_iff (s : ScopeState) :
    s.quiescent = true ↔ s = .unused ∨ s = .unusedAndClosed ∨ s = .joined := by
  cases s <;> simp [ScopeState.quiescent]

/-- `try-associate()` cannot push the count past `max_associations`. -/
theorem CountingScope.tryAssociate_count_le_max {I : Nat} {s : CountingScope}
    (h : s.count ≤ I) : (s.tryAssociate I).1.count ≤ I := by
  cases s with
  | mk c st r =>
    cases st <;> simp only [CountingScope.tryAssociate] at h ⊢ <;>
      first | omega | (split <;> simp at h ⊢ <;> omega)

/-- The invariant satisfied by every reachable scope: in a quiescent state
there are no associations and no registered join states, the count never
exceeds `max_associations`, and registered join states only exist in a
joining state with a positive count. -/
def ScopeInvariant (maxAssociations : Nat) (s : CountingScope) : Prop :=
  (s.state.quiescent = true → s.count = 0) ∧ s.count ≤ maxAssociations ∧
    (s.state.quiescent = true → s.registered = []) ∧
    (s.registered ≠ [] → (s.state = .openAndJoining ∨ s.state = .closedAndJoining) ∧ 1 ≤ s.count)

instance (maxAssociations : Nat) (s : CountingScope) : Decidable (ScopeInvariant maxAssociations s) := by
  unfold ScopeInvariant
  infer_instance

theorem ScopeInvariant.fresh (maxAssociations : Nat) : ScopeInvariant maxAssociations .fresh := by
  refine ⟨fun _ => rfl, Nat.zero_le _, fun _ => rfl, fun h => absurd h (by decide)⟩

/-- Every atomic operation preserves the invariant. -/
theorem ScopeInvariant.step (maxAssociations : Nat) {s : CountingScope}
    (h : ScopeInvariant maxAssociations s) (op : ScopeOp) :
    ScopeInvariant maxAssociations (s.step maxAssociations op) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases s with
  | mk c st r =>
    cases op with
    | tryAssociate =>
      simp only [CountingScope.step, CountingScope.tryAssociate]
      cases st <;> simp [ScopeInvariant, ScopeState.quiescent] at h1 h2 h3 h4 ⊢ <;>
        (try split) <;> simp_all <;> omega
    | disassociate =>
      simp only [CountingScope.step, CountingScope.disassociate]
      simp only [Bool.true_or, Bool.or_true, true_and, Bool.false_or, Bool.or_false, false_and,
        false_implies] at h1 h2 h3 h4
      split
      · simp only [ScopeInvariant]
        exact ⟨fun _ => trivial, Nat.zero_le _, fun _ => trivial, fun h => absurd h (by decide)⟩
      · rename_i hcond
        simp only [ScopeInvariant, Bool.not_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          not_or]
        refine ⟨fun hq => ?_, ?_, fun hq => h3 (by simpa using hq), fun hreg => ?_⟩
        · have hq' : st.quiescent = true := by simpa using hq
          have := h1 hq'
          have hc : c ≤ maxAssociations := h2
          omega
        · have hc : c ≤ maxAssociations := h2
          simp
          omega
        · have hj := (h4 hreg).1
          have hpos := (h4 hreg).2
          have hc : c ≤ maxAssociations := h2
          rcases hj with rfl | rfl
          · have hne : c - 1 ≠ 0 := fun h => hcond ⟨h, Or.inl rfl⟩
            exact ⟨Or.inl rfl, by omega⟩
          · have hne : c - 1 ≠ 0 := fun h => hcond ⟨h, Or.inr rfl⟩
            exact ⟨Or.inr rfl, by omega⟩
    | close =>
      simp only [CountingScope.step, CountingScope.close]
      cases st <;> simp [ScopeInvariant, ScopeState.quiescent] at h1 h2 h3 h4 ⊢ <;>
        simp_all
    | startJoin st' =>
      simp only [CountingScope.step, CountingScope.startJoinSender]
      split
      · rename_i hc
        simp only [ScopeInvariant] at h1 h2 h3 h4
        simp only [Bool.true_or, Bool.or_true, true_and]
        refine ⟨fun _ => ?_, h2, fun _ => ?_, fun h => ?_⟩
        · omega
        · refine Classical.byContradiction fun hne => ?_
          have := (h4 hne).2
          omega
        · have := (h4 h).2
          omega
      · cases st <;> simp [ScopeInvariant, ScopeState.quiescent] at h1 h2 h3 h4 ⊢ <;>
          simp_all <;> omega


/-- Every reachable scope satisfies the invariant. -/
theorem Reachable.invariant {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) : ScopeInvariant maxAssociations s := by
  induction h with
  | fresh => exact ScopeInvariant.fresh maxAssociations
  | tryAssociate a => rename_i _ ih; exact ScopeInvariant.step _ ih ScopeOp.tryAssociate
  | disassociate a => rename_i _ ih; exact ScopeInvariant.step _ ih ScopeOp.disassociate
  | close a => rename_i _ ih; exact ScopeInvariant.step _ ih ScopeOp.close
  | startJoin a st => rename_i _ ih; exact ScopeInvariant.step _ ih (ScopeOp.startJoin st)

/-- In a quiescent state (`unused`, `unused-and-closed`, `joined`) a reachable
scope has no associations. -/
theorem Reachable.quiescent_count_zero {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) (hq : s.state.quiescent = true) :
    s.count = 0 := (h.invariant).1 hq

/-- A reachable scope never holds more than `max_associations` associations. -/
theorem Reachable.count_le_max {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) : s.count ≤ maxAssociations := (h.invariant).2.1

/-- A reachable scope in a quiescent state has no registered join states. -/
theorem Reachable.quiescent_no_registered {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) (hq : s.state.quiescent = true) :
    s.registered = [] := (h.invariant).2.2.1 hq

/-- A reachable scope can be destroyed without terminating exactly in a
quiescent state. -/
theorem Reachable.destructor_safe_iff_quiescent {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) :
    s.destructorTerminates = false ↔ s.state.quiescent = true := by
  cases s with
  | mk c st r =>
    cases st <;> simp [CountingScope.destructorTerminates, ScopeState.quiescent]

/-- A reachable scope in a quiescent state has no associations, so
`start-join-sender` on it completes inline. -/
theorem Reachable.startJoin_quiescent_inline {maxAssociations : Nat} {s : CountingScope}
    (h : Reachable maxAssociations s) (hq : s.state.quiescent = true) (st : Nat) :
    (s.startJoinSender st).1 = true := by
  have := h.quiescent_count_zero hq
  simp only [CountingScope.startJoinSender, this]
  rfl

/-- A scope that has started a join sender and then loses its last association
joins and completes every registered state. -/
theorem Reachable.join_completes {maxAssociations : Nat} {s : CountingScope}
    (_h : Reachable maxAssociations s) (hj : s.state = .openAndJoining ∨ s.state = .closedAndJoining)
    (hc : s.count = 1) :
    s.disassociate.1.state = .joined ∧ s.disassociate.2 = s.registered := by
  simp only [CountingScope.disassociate, hc, true_and]
  simp [hj]

/-! ### `impls-for<scope-join-t>` ([exec.counting.scopes.general]/4) -/

/-- The receiver `rcvr-t` of the join state: forwards every completion
operation to `rcvr` and `get_env` to `get_env(rcvr)`. -/
structure JoinReceiver (Rcvr : Type) where
  /-- The wrapped receiver. -/
  rcvr : Rcvr
  deriving Repr

/-- `set_value()` → `execution::set_value(std::move(rcvr))`. -/
def JoinReceiver.setValue (_r : JoinReceiver Rcvr) : Completion V E := .value none
/-- `set_error(e)` → `execution::set_error(std::move(rcvr), std::forward<E>(e))`. -/
def JoinReceiver.setError (_r : JoinReceiver Rcvr) (e : E) : Completion V E := .error e
/-- `set_stopped()` → `execution::set_stopped(std::move(rcvr))`. -/
def JoinReceiver.setStopped (_r : JoinReceiver Rcvr) : Completion V E := .stopped
/-- `get_env()` → `execution::get_env(rcvr)`. -/
def JoinReceiver.getEnv (envOf : Rcvr → Env R) (r : JoinReceiver Rcvr) : Env R := envOf r.rcvr

/-- The operation state `impls-for<scope-join-t>::state<Scope, Rcvr>`. -/
structure JoinState (Op : Type) where
  /-- `scope`. -/
  scope : ScopeId
  /-- `receiver`. -/
  receiver : Nat
  /-- `op`: `connect(schedule(get_start_scheduler(get_env(rcvr))), rcvr-t(rcvr))`. -/
  op : Op
  deriving Repr

/-- The constructor: `op` is connected to the scheduled sender of the
receiver's start scheduler. -/
def JoinState.construct (scope : ScopeId) (rcvr : Nat) (connect : Sndr → JoinReceiver Nat → Op)
    (schedule : Scheduler R → Sndr) (getStartScheduler : Nat → Option (Scheduler R))
    (rcvr' : JoinReceiver Nat) : JoinState Op :=
  ⟨scope, rcvr, connect (schedule ((getStartScheduler rcvr'.rcvr).getD ⟨0, Env.empty⟩)) rcvr'⟩

/-- `complete()`: `start(op)`. -/
def JoinState.complete (start : Op → α) (s : JoinState Op) : α := start s.op

/-- `complete-inline()`: `set_value(std::move(receiver))`. -/
def JoinState.completeInline (_s : JoinState Op) : Completion V E := .value none

/-- `start` of the impls: if `scope->start-join-sender(s)` is `true`, complete
inline; otherwise the scheduled operation is started and completes later. -/
def JoinState.start (_maxAssociations : Nat) (start : Op → α)
    (scopeState : CountingScope) (s : JoinState Op) : Sum (Completion V E) α :=
  if (scopeState.startJoinSender s.receiver).1 then .inl s.completeInline
  else .inr (s.complete start)

/-- Inline completion happens exactly when `start-join-sender` returns `true`. -/
theorem JoinState.start_inline_iff (maxAssociations : Nat) (start : Op → α)
    (scopeState : CountingScope) (s : JoinState Op) :
    ∃ c, JoinState.start (V := V) (E := E) maxAssociations start scopeState s = .inl c ↔
      (scopeState.startJoinSender s.receiver).1 = true := by
  simp only [JoinState.start]
  split
  · rename_i h
    exact ⟨s.completeInline, by simp [h]⟩
  · rename_i h
    exact ⟨.value none, by simp [h]⟩

/-- An inline completion is a value completion without datums. -/
theorem JoinState.completeInline_eq (s : JoinState Op) :
    JoinState.completeInline (V := V) (E := E) s = Completion.value none := rfl

/-! ### `association-t<Scope>` ([exec.counting.scopes.general]/5) -/

/-- `association-t<Scope>`: holds a pointer to its associated scope. -/
structure Association where
  /-- `assoc.scope` of type `Scope*`. -/
  scope : Option ScopeId
  deriving Repr, DecidableEq, Inhabited

/-- `assoc` is engaged when `assoc.scope != nullptr`. -/
def Association.engaged (a : Association) : Bool := a.scope.isSome

/-- `static_cast<bool>(assoc)`. -/
def Association.toBool (a : Association) : Bool := a.engaged

/-- If engaged, `assoc.try_associate()` is `assoc.scope->try-associate()`;
`scopeTry s` is that call's result (`none` = disengaged), which yields an
association with `*this`. -/
def Association.tryAssociate (scopeTry : ScopeId → Option ScopeId) (a : Association) :
    Association :=
  match a.scope with
  | none => ⟨none⟩
  | some s => ⟨scopeTry s⟩

/-- The association owned by `assoc` is released by invoking
`assoc.scope->disassociate()`. -/
def Association.release (disassociate : ScopeId → α) (a : Association) : Option α :=
  a.scope.map disassociate

theorem Association.default_not_engaged : Association.engaged ⟨none⟩ = false := rfl

theorem Association.not_engaged_tryAssociate (scopeTry : ScopeId → Option ScopeId) :
    Association.engaged (Association.tryAssociate scopeTry ⟨none⟩) = false := rfl

/-- An engaged association's `try_associate()` re-engages with the scope when
`scope->try-associate()` accepts it and is disengaged otherwise. -/
theorem Association.tryAssociate_scope (scopeTry : ScopeId → Option ScopeId) (s : ScopeId) :
    Association.tryAssociate scopeTry ⟨some s⟩ = ⟨scopeTry s⟩ := rfl

theorem Association.tryAssociate_rejected (scopeTry : ScopeId → Option ScopeId) (s : ScopeId)
    (h : scopeTry s = none) : (Association.tryAssociate scopeTry ⟨some s⟩).engaged = false := by
  simp only [Association.tryAssociate, h, Association.engaged]
  rfl

theorem Association.release_engaged (disassociate : ScopeId → α) (s : ScopeId) :
    Association.release disassociate ⟨some s⟩ = some (disassociate s) := rfl

theorem Association.release_disengaged (disassociate : ScopeId → α) :
    Association.release disassociate ⟨none⟩ = none := rfl

/-! ### `simple_counting_scope::token` ([exec.simple.counting.token]) -/

/-- `simple_counting_scope::token` ([exec.simple.counting.token]/1). -/
structure ScopeToken where
  /-- `token.scope`. -/
  scope : ScopeId
  deriving Repr, DecidableEq, Inhabited

/-- `get_token()` ([exec.simple.counting.mem]/1, [exec.scope.counting]/2): a token whose `scope` is
`this`. -/
def CountingScope.getToken (id : ScopeId) (_s : CountingScope) : ScopeToken := ⟨id⟩

/-- `token.wrap(sndr)` returns `std::forward<Sender>(snd)` ([exec.simple.counting.token]/2). -/
def ScopeToken.wrap (_self : ScopeToken) (sndr : Sender) : Sender := sndr

theorem ScopeToken.wrap_forward (self : ScopeToken) (sndr : Sender) : self.wrap sndr = sndr := rfl

/-- `token.try_associate()` is `scope->try-associate()` ([exec.simple.counting.token]/3,
[exec.scope.counting]/8). -/
def ScopeToken.tryAssociate (maxAssociations : Nat) (scopeOf : ScopeId → CountingScope)
    (self : ScopeToken) : CountingScope × Bool :=
    (scopeOf self.scope).tryAssociate maxAssociations

/-- The token's `try_associate()` on a closed scope yields no association. -/
theorem ScopeToken.tryAssociate_closed (maxAssociations : Nat) (scopeOf : ScopeId → CountingScope)
    (self : ScopeToken) (h : (scopeOf self.scope).close = scopeOf self.scope) :
    (self.tryAssociate maxAssociations scopeOf).2 = false := by
  have := CountingScope.tryAssociate_after_close maxAssociations (scopeOf self.scope)
  rw [h] at this
  exact this

/-! ### `counting_scope` ([exec.scope.counting]) -/

/-- `counting_scope` ([exec.scope.counting]/1): a `simple_counting_scope`'s
state plus an `inplace_stop_source s_source`. -/
structure CountingScopeWithStop where
  /-- The counting state shared with `simple_counting_scope`. -/
  scope : CountingScope
  /-- `s_source`. -/
  s_source : StopSource
  deriving Repr, DecidableEq

/-- `request_stop()` ([exec.scope.counting]/3-4): equivalent to
`s_source.request_stop()`. -/
def CountingScopeWithStop.requestStop (s : CountingScopeWithStop) : CountingScopeWithStop :=
  { s with s_source := s.s_source.requestStop }

theorem CountingScopeWithStop.requestStop_eq (s : CountingScopeWithStop) :
    (s.requestStop).s_source = s.s_source.requestStop := rfl

/-- After `request_stop()` the scope's token reports stop requested. -/
theorem CountingScopeWithStop.requestStop_token (s : CountingScopeWithStop) :
    (s.requestStop).s_source.getToken.stopRequested = true := by
  cases s with | mk sc src => cases src <;> rfl

/-- `request_stop()` leaves the counting state alone. -/
theorem CountingScopeWithStop.requestStop_scope (s : CountingScopeWithStop) :
    (s.requestStop).scope = s.scope := rfl

/-- A sender wrapped by `stop-when(sndr, token)`: completes by the inner
sender's completion, or with `set_stopped` when the token requests stop first. -/
structure StopWhenSender (Sender : Type) where
  /-- The inner sender. -/
  inner : Sender
  /-- The stop token. -/
  token : StopToken
  deriving Repr

/-- What the wrapped sender does when started: forward the inner completion,
or stop. -/
def StopWhenSender.start (self : StopWhenSender Sender)
    (innerCompletion : Option (Completion V E)) : Completion V E :=
  if self.token.stopRequested then .stopped
  else match innerCompletion with
    | some c => c
    | none => .stopped

theorem StopWhenSender.start_stops (self : StopWhenSender Sender)
    (h : self.token.stopRequested = true) (c : Option (Completion V E)) :
    self.start c = .stopped := by simp [StopWhenSender.start, h]

theorem StopWhenSender.start_forwards (self : StopWhenSender Sender)
    (h : self.token.stopRequested = false) (c : Completion V E) :
    self.start (some c) = c := by simp [StopWhenSender.start, h]

/-- `counting_scope::token::wrap(sndr)` ([exec.scope.counting]/7): equivalent to
`stop-when(std::forward<Sender>(snd), scope->s_source.get_token())`. -/
def CountingScopeWithStop.tokenWrap (s : CountingScopeWithStop) (sndr : Sender) :
    StopWhenSender Sender :=
  ⟨sndr, s.s_source.getToken⟩

/-- The wrapped sender carries the scope's stop token. -/
theorem CountingScopeWithStop.tokenWrap_token (s : CountingScopeWithStop) (sndr : Sender) :
    (s.tokenWrap sndr).token = s.s_source.getToken := rfl

/-- Wrapping after `request_stop()` yields a sender that stops immediately. -/
theorem CountingScopeWithStop.tokenWrap_after_stop (s : CountingScopeWithStop) (sndr : Sender)
    (c : Option (Completion V E)) :
    (s.requestStop.tokenWrap sndr).start c = .stopped := by
  exact StopWhenSender.start_stops _ (s.requestStop_token) c

end CppStd.Exec.Part04
