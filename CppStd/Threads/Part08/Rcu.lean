import CppStd.Core
import CppStd.Threads.Part08.Exec

/-!
# Read-copy update, general ([saferecl.rcu.general]/3–/6)

The correspondence between `lock` and `unlock` invocations (/3) is stated on
the sequence of a thread's `lock`/`unlock` invocations on one domain, in
sequenced order. A region of RCU protection (/4) is a lock and its
corresponding unlock. Scheduled evaluations (/5, /6) are related to regions
through the execution's happens-before relations.
-/

namespace CppStd.Threads.Part08

/-- Identity of an `rcu_domain` object. -/
abbrev DomainId := Nat

/-- A `lock` or `unlock` invocation on an `rcu_domain`. -/
inductive DomEvent where
  | lock
  | unlock
  deriving Repr, DecidableEq, Inhabited

/-- The invocations of `lock` and `unlock` on one domain by one thread, in
sequenced order: position `i` is sequenced before position `j` iff `i < j`
([intro.seq]). -/
abbrev Trace := List DomEvent

/-- Whether position `i` of the trace is a `lock` invocation. -/
def Trace.isLock (tr : Trace) (i : Nat) : Bool := tr[i]? == some DomEvent.lock

/-- Whether position `i` of the trace is an `unlock` invocation. -/
def Trace.isUnlock (tr : Trace) (i : Nat) : Bool := tr[i]? == some DomEvent.unlock

/-! ### Bounded quantifiers -/

/-- `p` holds on every position `k` with `s ≤ k < s + n`. -/
def allFrom (p : Nat → Bool) (s n : Nat) : Bool :=
  match n with
  | 0 => true
  | n + 1 => p s && allFrom p (s + 1) n

/-- `p` holds on some position `k` with `s ≤ k < s + n`. -/
def anyFrom (p : Nat → Bool) (s n : Nat) : Bool :=
  match n with
  | 0 => false
  | n + 1 => p s || anyFrom p (s + 1) n

theorem allFrom_iff {p : Nat → Bool} {s n : Nat} :
    allFrom p s n = true ↔ ∀ k, s ≤ k → k < s + n → p k = true := by
  induction n generalizing s with
  | zero =>
      constructor
      · intro _ k hk1 hk2; omega
      · intro _; rfl
  | succ n ih =>
      rw [allFrom, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ k hk1 hk2
        by_cases hk : k = s
        · subst hk; exact h1
        · exact h2 k (by omega) (by omega)
      · intro h
        exact ⟨h s (Nat.le_refl s) (by omega), fun k hk1 hk2 => h k (by omega) (by omega)⟩

theorem anyFrom_iff {p : Nat → Bool} {s n : Nat} :
    anyFrom p s n = true ↔ ∃ k, s ≤ k ∧ k < s + n ∧ p k = true := by
  induction n generalizing s with
  | zero =>
      constructor
      · intro h; simp [anyFrom] at h
      · rintro ⟨x, hx1, hx2, -⟩; omega
  | succ n ih =>
      rw [anyFrom, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨k, hk1, hk2, hk⟩)
        · exact ⟨s, Nat.le_refl s, by omega, h⟩
        · exact ⟨k, by omega, by omega, hk⟩
      · rintro ⟨k, hk1, hk2, hk⟩
        by_cases hks : k = s
        · subst hks; exact Or.inl hk
        · exact Or.inr ⟨k, by omega, by omega, hk⟩

theorem allFrom_congr {p q : Nat → Bool} (s n : Nat)
    (h : ∀ k, s ≤ k → k < s + n → p k = q k) : allFrom p s n = allFrom q s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [allFrom, allFrom, h s (Nat.le_refl s) (by omega),
        ih (s + 1) (fun k hk1 hk2 => h k (by omega) (by omega))]

theorem anyFrom_congr {p q : Nat → Bool} (s n : Nat)
    (h : ∀ k, s ≤ k → k < s + n → p k = q k) : anyFrom p s n = anyFrom q s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [anyFrom, anyFrom, h s (Nat.le_refl s) (by omega),
        ih (s + 1) (fun k hk1 hk2 => h k (by omega) (by omega))]

/-! ### Correspondence of `lock` and `unlock` -/

/-- [saferecl.rcu.general]/3, by structural recursion on the distance
`U - L` (the recursive clause only ever asks about strictly nested pairs
`L2 < U2` with `L < L2` and `U2 < U`, whose distance is smaller).
`corr tr d L U` is exact whenever `U - L ≤ d` (`corr_irrelevant`). -/
def corr (tr : Trace) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | d + 1, L, U =>
      L < U && tr.isLock L && tr.isUnlock U &&
        (allFrom (fun k => !tr.isLock k) (L + 1) (U - L - 1) ||
          allFrom (fun U2 => !tr.isUnlock U2 ||
            anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1))
            (L + 1) (U - L - 1))

/-- [saferecl.rcu.general]/3: an invocation of `unlock` `U` on a domain
corresponds to an invocation of `lock` `L` on the domain if `L` is sequenced
before `U` and either
* no other invocation of `lock` on the domain is sequenced after `L` and
  before `U`, or
* every invocation of `unlock` `U2` on the domain such that `L` is sequenced
  before `U2` and `U2` is sequenced before `U` corresponds to an invocation
  of `lock` `L2` on the domain such that `L` is sequenced before `L2` and
  `L2` is sequenced before `U2`.

This phrasing is `corresponds_iff` below. -/
def Corresponds (tr : Trace) (L U : Nat) : Prop := corr tr (U - L) L U = true

/-- `corr` is exact for every `d` with `U - L ≤ d`: the distance argument
only bounds the recursion depth. -/
theorem corr_irrelevant : ∀ d tr d' L U, U - L ≤ d → U - L ≤ d' →
    corr tr d L U = corr tr d' L U := by
  intro d
  induction d with
  | zero =>
      intro tr d' L U hle _
      have h : ¬ L < U := by omega
      cases d' with
      | zero => rfl
      | succ d' =>
          have hfalse : (decide (L < U)) = false := by simp [h]
          simp only [corr, hfalse, Bool.false_and]
  | succ d ih =>
      intro tr d' L U hle hle'
      cases d' with
      | zero =>
          have h : ¬ L < U := by omega
          have hfalse : (decide (L < U)) = false := by simp [h]
          simp only [corr, hfalse, Bool.false_and]
      | succ d' =>
          rw [corr, corr]
          have hany (U2 : Nat) (hk2 : U2 < L + 1 + (U - L - 1)) :
              anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1) =
              anyFrom (fun L2 => tr.isLock L2 && corr tr d' L2 U2) (L + 1) (U2 - L - 1) :=
            anyFrom_congr _ _ (fun L2 hk1 _ => by rw [ih tr d' L2 U2 (by omega) (by omega)])
          have h1 : allFrom (fun k => !tr.isLock k) (L + 1) (U - L - 1) =
              allFrom (fun k => !tr.isLock k) (L + 1) (U - L - 1) := allFrom_congr _ _ (fun k _ _ => rfl)
          have h2 : allFrom (fun U2 => !tr.isUnlock U2 ||
                anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1))
                (L + 1) (U - L - 1) =
              allFrom (fun U2 => !tr.isUnlock U2 ||
                anyFrom (fun L2 => tr.isLock L2 && corr tr d' L2 U2) (L + 1) (U2 - L - 1))
                (L + 1) (U - L - 1) :=
            allFrom_congr _ _ (fun U2 _ hk2 => by rw [hany U2 hk2])
          rw [h1, h2]

theorem corr_iff (tr : Trace) :
    ∀ d L U, U - L ≤ d → (corr tr d L U = true ↔
      L < U ∧ tr.isLock L = true ∧ tr.isUnlock U = true ∧
        ((∀ k, L < k → k < U → tr.isLock k = false) ∨
          (∀ U2, L < U2 → U2 < U → tr.isUnlock U2 = true →
            ∃ L2, L < L2 ∧ L2 < U2 ∧ tr.isLock L2 = true ∧ Corresponds tr L2 U2))) := by
  intro d
  induction d with
  | zero =>
      intro L U hle
      have h : ¬ L < U := by omega
      constructor
      · intro hcorr
        rw [corr] at hcorr
        exact absurd hcorr (by simp)
      · rintro ⟨h1, -⟩
        exact absurd h1 h
  | succ d ih =>
      intro L U hle
      rw [corr]
      have outer_iff : allFrom (fun k => !tr.isLock k) (L + 1) (U - L - 1) = true ↔
          ∀ k, L < k → k < U → tr.isLock k = false := by
        rw [allFrom_iff]
        constructor
        · intro h k hk1 hk2
          have := h k (by omega) (by omega)
          simpa using this
        · intro h k hk1 hk2
          have := h k (by omega) (by omega)
          simpa using this
      have nested_iff : allFrom (fun U2 => !tr.isUnlock U2 ||
            anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1))
              (L + 1) (U - L - 1) = true ↔
          (∀ U2, L < U2 → U2 < U → tr.isUnlock U2 = true →
            ∃ L2, L < L2 ∧ L2 < U2 ∧ tr.isLock L2 = true ∧ Corresponds tr L2 U2) := by
        rw [allFrom_iff]
        constructor
        · intro h U2 h1 h2 hU2
          have hU := h U2 (by omega) (by omega)
          rw [hU2, Bool.not_true, Bool.false_or] at hU
          obtain ⟨k, hk1, hk2, hk⟩ := anyFrom_iff.mp hU
          rw [Bool.and_eq_true] at hk
          obtain ⟨hlock, hc⟩ := hk
          refine ⟨k, by omega, by omega, hlock, ?_⟩
          have h1' := hc
          rw [corr_irrelevant d tr (U2 - k) k U2 (by omega) (Nat.le_refl _)] at h1'
          exact h1'
        · intro h U2 h1 h2
          cases hU2 : tr.isUnlock U2 with
          | true =>
            simp only [Bool.not_true, Bool.false_or]
            obtain ⟨L2, ⟨hl1, ⟨hl2, ⟨hlock, hc⟩⟩⟩⟩ := h U2 (by omega) (by omega) hU2
            rw [Corresponds, ← corr_irrelevant d tr (U2 - L2) L2 U2 (by omega) (Nat.le_refl _)] at hc
            have hcorr : corr tr d L2 U2 = true := hc
            refine anyFrom_iff.mpr ⟨L2, by omega, by omega, ?_⟩
            rw [Bool.and_eq_true]
            exact ⟨hlock, hcorr⟩
          | false =>
            simp only [Bool.not_false, Bool.true_or]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, outer_iff, nested_iff]
      constructor
      · rintro ⟨⟨⟨h, hL⟩, hU⟩, hNoLock | hNest⟩
        · exact ⟨h, hL, hU, Or.inl hNoLock⟩
        · exact ⟨h, hL, hU, Or.inr hNest⟩
      · rintro ⟨h, ⟨hL, ⟨hU, hNoLock | hNest⟩⟩⟩
        · exact ⟨⟨⟨h, hL⟩, hU⟩, Or.inl hNoLock⟩
        · exact ⟨⟨⟨h, hL⟩, hU⟩, Or.inr hNest⟩

/-- The draft's phrasing of [saferecl.rcu.general]/3. -/
theorem corresponds_iff (tr : Trace) (L U : Nat) :
    Corresponds tr L U ↔
      L < U ∧ tr.isLock L = true ∧ tr.isUnlock U = true ∧
        ((∀ k, L < k → k < U → tr.isLock k = false) ∨
          (∀ U2, L < U2 → U2 < U → tr.isUnlock U2 = true →
            ∃ L2, L < L2 ∧ L2 < U2 ∧ tr.isLock L2 = true ∧ Corresponds tr L2 U2)) :=
  corr_iff tr (U - L) L U (Nat.le_refl _)

namespace Corresponds

theorem lt {tr : Trace} {L U : Nat} (h : Corresponds tr L U) : L < U :=
  ((corresponds_iff tr L U).mp h).1

theorem is_lock {tr : Trace} {L U : Nat} (h : Corresponds tr L U) : tr.isLock L = true :=
  ((corresponds_iff tr L U).mp h).2.1

theorem is_unlock {tr : Trace} {L U : Nat} (h : Corresponds tr L U) : tr.isUnlock U = true :=
  ((corresponds_iff tr L U).mp h).2.2.1

/-- The outer case: a `lock` with no other `lock` sequenced before `U`. -/
theorem outer {tr : Trace} {L U : Nat} (h : L < U) (hL : tr.isLock L = true)
    (hU : tr.isUnlock U = true) (hNoLock : ∀ k, L < k → k < U → tr.isLock k = false) :
    Corresponds tr L U := (corresponds_iff tr L U).mpr ⟨h, hL, hU, Or.inl hNoLock⟩

/-- The nested case. -/
theorem nested {tr : Trace} {L U : Nat} (h : L < U) (hL : tr.isLock L = true)
    (hU : tr.isUnlock U = true)
    (hNest : ∀ U2, L < U2 → U2 < U → tr.isUnlock U2 = true →
      ∃ L2, L < L2 ∧ L2 < U2 ∧ tr.isLock L2 = true ∧ Corresponds tr L2 U2) :
    Corresponds tr L U := (corresponds_iff tr L U).mpr ⟨h, hL, hU, Or.inr hNest⟩

/-- If some `lock` lies strictly inside the region, every intermediate `unlock`
is closed by a `lock` nested inside the region: the outer case is impossible
for `(L, U)` and the nested case applies. -/
theorem nested_of_unlock {tr : Trace} {L U : Nat} (h : Corresponds tr L U)
    (hex : ∃ k, L < k ∧ k < U ∧ tr.isLock k = true)
    (U2 : Nat) (h1 : L < U2) (h2 : U2 < U) (hU2 : tr.isUnlock U2 = true) :
    ∃ L2, L < L2 ∧ L2 < U2 ∧ tr.isLock L2 = true ∧ Corresponds tr L2 U2 := by
  obtain ⟨_, _, _, hNoLock | hNest⟩ := (corresponds_iff tr L U).mp h
  · obtain ⟨k, hk1, hk2, hk⟩ := hex
    exact absurd (hNoLock k hk1 hk2) (by rw [hk]; simp)
  · exact hNest U2 h1 h2 hU2

end Corresponds

/-! ### Correspondence depends only on positions up to the unlock -/

/-- Correspondence of `L` and `U` only depends on the trace at positions
`≤ U`. -/
theorem corr_congr : ∀ d tr tr' L U, U - L ≤ d →
    (∀ k, k ≤ U → tr[k]? = tr'[k]?) → corr tr d L U = corr tr' d L U := by
  intro d
  induction d with
  | zero => intro tr tr' L U _ _; rfl
  | succ d ih =>
      intro tr tr' L U hle hget
      rw [corr, corr]
      by_cases hLU : L < U
      · have hLock (k : Nat) (hk : k < U) : tr.isLock k = tr'.isLock k := by
          simp only [Trace.isLock, hget k (Nat.le_of_lt hk)]
        have hUnlock (k : Nat) (hk : k ≤ U) : tr.isUnlock k = tr'.isUnlock k := by
          simp only [Trace.isUnlock, hget k hk]
        rw [hLock L hLU, hUnlock U (Nat.le_refl U)]
        have hany (U2 : Nat) (hk2 : U2 < L + 1 + (U - L - 1)) :
            anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1) =
            anyFrom (fun L2 => tr'.isLock L2 && corr tr' d L2 U2) (L + 1) (U2 - L - 1) :=
          anyFrom_congr _ _ (fun L2 hk1 _ => by
            rw [hLock L2 (by omega), ih tr tr' L2 U2 (by omega) (fun k hku => hget k (by omega))])
        have h1 : allFrom (fun k => !tr.isLock k) (L + 1) (U - L - 1) =
            allFrom (fun k => !tr'.isLock k) (L + 1) (U - L - 1) :=
          allFrom_congr _ _ (fun k _ _ => by rw [hLock k (by omega)])
        have h2 : allFrom (fun U2 => !tr.isUnlock U2 ||
              anyFrom (fun L2 => tr.isLock L2 && corr tr d L2 U2) (L + 1) (U2 - L - 1))
              (L + 1) (U - L - 1) =
            allFrom (fun U2 => !tr'.isUnlock U2 ||
              anyFrom (fun L2 => tr'.isLock L2 && corr tr' d L2 U2) (L + 1) (U2 - L - 1))
              (L + 1) (U - L - 1) :=
          allFrom_congr _ _ (fun U2 _ hk2 => by rw [hUnlock U2 (by omega), hany U2 hk2])
        rw [h1, h2]
      · have hfalse : (decide (L < U)) = false := by simp [hLU]
        simp only [hfalse, Bool.false_and]

theorem corresponds_congr (tr tr' : Trace) (L U : Nat) (hget : ∀ k, k ≤ U → tr[k]? = tr'[k]?) :
    Corresponds tr L U ↔ Corresponds tr' L U := by
  rw [Corresponds, Corresponds, corr_congr (U - L) tr tr' L U (Nat.le_refl _) hget]

/-- Correspondence in a prefix equals correspondence in the whole trace. -/
theorem corresponds_prefix (pre rest : Trace) (L U : Nat) (hU : U < pre.length) :
    Corresponds pre L U ↔ Corresponds (pre ++ rest) L U := by
  refine corresponds_congr pre (pre ++ rest) L U fun k hk => ?_
  rw [List.getElem?_append_left (by omega)]

/-! ### The stack pairing -/

/-- The pairing intended by the note in [saferecl.rcu.general]/3 ("this pairs
nested locks and unlocks on a given domain in each thread"): each `unlock`
closes the most recently opened, still open, `lock`. Processes the trace from
position `i` with `fuel` steps left, the stack `st` of open lock positions
(most recent first), collecting the pairs (lock, unlock) in reverse order of
closing. Returns `none` if an `unlock` has no open `lock` or if a `lock` is
left open at the end. -/
def pairUpGo (tr : Trace) : Nat → Nat → List Nat → List (Nat × Nat) →
    Option (List (Nat × Nat))
  | 0, _, st, acc => if st.isEmpty then some acc.reverse else none
  | fuel + 1, i, st, acc =>
      match tr[i]? with
      | none => if st.isEmpty then some acc.reverse else none
      | some .lock => pairUpGo tr fuel (i + 1) (i :: st) acc
      | some .unlock =>
          match st with
          | [] => none
          | L :: st' => pairUpGo tr fuel (i + 1) st' ((L, i) :: acc)

/-- Pairing of a whole trace. -/
def pairUp (tr : Trace) : Option (List (Nat × Nat)) := pairUpGo tr tr.length 0 [] []

/-- A list of positions, most recent first, in which every later element is
smaller than every earlier one. -/
inductive Desc : List Nat → Prop where
  | nil : Desc []
  | cons (a : Nat) (rest : List Nat) : (∀ b ∈ rest, b < a) → Desc rest → Desc (a :: rest)

/-- Invariant of `pairUpGo` at position `i` with stack `st` (most recent
first) and accumulated pairs `acc` (reverse order of closing). -/
structure PairInv (tr : Trace) (i : Nat) (st : List Nat) (acc : List (Nat × Nat)) : Prop where
  /-- Every pair recorded so far is closed before `i` and corresponds. -/
  acc_corr : ∀ p ∈ acc, p.2 < i ∧ Corresponds tr p.1 p.2
  /-- Every open position is a `lock` before `i`. -/
  st_locks : ∀ L ∈ st, L < i ∧ tr.isLock L = true
  /-- Open locks are stacked from most to least recent. -/
  st_desc : Desc st
  /-- Every `unlock` before `i` that came after a still-open `lock` `L` was
  closed by a `lock` opened after `L`, already recorded in `acc`. -/
  closed_after : ∀ L ∈ st, ∀ U2, tr.isUnlock U2 = true → U2 < i → L < U2 →
    ∃ L2, L < L2 ∧ (L2, U2) ∈ acc

/-- Soundness of the stack pairing: every pair it produces is a
corresponding (lock, unlock) pair in the sense of [saferecl.rcu.general]/3. -/
theorem pairUpGo_sound : ∀ fuel tr i st acc ps, PairInv tr i st acc →
    pairUpGo tr fuel i st acc = some ps → ∀ p ∈ ps, Corresponds tr p.1 p.2 := by
  intro fuel
  induction fuel with
  | zero =>
      intro tr i st acc ps hinv hr
      rw [pairUpGo] at hr
      split at hr
      · have hr' := Option.some.inj hr
        intro p hp
        rw [← hr'] at hp
        rw [List.mem_reverse] at hp
        exact (hinv.acc_corr p hp).2
      · cases hr
  | succ fuel ih =>
      intro tr i st acc ps hinv hr
      simp only [pairUpGo] at hr
      cases hget : tr[i]? with
      | none =>
          simp only [hget] at hr
          split at hr
          · have hr' := Option.some.inj hr
            intro p hp
            rw [← hr'] at hp
            rw [List.mem_reverse] at hp
            exact (hinv.acc_corr p hp).2
          · cases hr
      | some e =>
          simp only [hget] at hr
          cases e with
          | lock =>
              have hlock : tr.isLock i = true := by simp only [Trace.isLock, hget]; rfl
              refine ih tr (i + 1) (i :: st) acc ps ⟨fun p hp =>
                ⟨Nat.lt_succ_of_lt (hinv.acc_corr p hp).1, (hinv.acc_corr p hp).2⟩, ?_, ?_, ?_⟩ ?_
              · intro L hl
                rcases List.mem_cons.mp hl with rfl | hl
                · exact ⟨by omega, hlock⟩
                · have h1 := (hinv.st_locks L hl).1
                  exact ⟨by omega, (hinv.st_locks L hl).2⟩
              · exact Desc.cons i st (fun L' hl => (hinv.st_locks L' hl).1) hinv.st_desc
              · intro L hl U2 hU2 hU2i hLU2
                rcases List.mem_cons.mp hl with rfl | hl
                · omega
                · have hne : U2 ≠ i := by
                    intro heqU
                    rw [heqU, Trace.isUnlock, hget] at hU2
                    simp at hU2
                  exact hinv.closed_after L hl U2 hU2 (by omega) hLU2
              · exact hr
          | unlock =>
              have hunlock : tr.isUnlock i = true := by simp only [Trace.isUnlock, hget]; rfl
              cases st with
              | nil => simp at hr
              | cons L st' =>
                  have hLmem : L ∈ L :: st' := List.mem_cons_self ..
                  have hLlock : tr.isLock L = true := (hinv.st_locks L hLmem).2
                  have hLi : L < i := (hinv.st_locks L hLmem).1
                  -- the pair `(L, i)` corresponds: nested case
                  have hcorr : Corresponds tr L i := by
                    refine Corresponds.nested hLi hLlock hunlock ?_
                    intro U2 h1 h2 hU2
                    obtain ⟨L2, hLL2, hmem⟩ := hinv.closed_after L hLmem U2 hU2 h2 h1
                    obtain ⟨hU2lt, hc⟩ := hinv.acc_corr (L2, U2) hmem
                    exact ⟨L2, hLL2, hc.lt, hc.is_lock, hc⟩
                  have hdesc : Desc st' := by
                    cases hinv.st_desc with
                    | cons _ _ hlt hdesc => exact hdesc
                  have hlt : ∀ b ∈ st', b < L := by
                    cases hinv.st_desc with
                    | cons _ _ hlt _ => exact hlt
                  refine ih tr (i + 1) st' ((L, i) :: acc) ps ⟨?_, ?_, ?_, ?_⟩ ?_
                  · intro p hp
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact ⟨by omega, hcorr⟩
                    · have h1 := (hinv.acc_corr p hp).1
                      exact ⟨by omega, (hinv.acc_corr p hp).2⟩
                  · intro L' hl
                    have h1 := (hinv.st_locks L' (List.mem_cons_of_mem _ hl)).1
                    exact ⟨by omega, (hinv.st_locks L' (List.mem_cons_of_mem _ hl)).2⟩
                  · exact hdesc
                  · intro L' hl U2 hU2 hU2i hL'U2
                    rcases Nat.lt_or_ge U2 i with h | h
                    · obtain ⟨L2, h1, h2⟩ := hinv.closed_after L' (List.mem_cons_of_mem _ hl) U2 hU2 h hL'U2
                      exact ⟨L2, h1, List.mem_cons_of_mem _ h2⟩
                    · have heq : U2 = i := Nat.le_antisymm (Nat.le_of_lt_succ hU2i) h
                      subst heq
                      exact ⟨L, hlt L' hl, List.mem_cons_self ..⟩
                  · exact hr

/-- Every pair produced by `pairUp` corresponds. -/
theorem pairUp_sound (tr : Trace) {ps} (h : pairUp tr = some ps) :
    ∀ p ∈ ps, Corresponds tr p.1 p.2 :=
  pairUpGo_sound tr.length tr 0 [] [] ps
    ⟨fun _ hm => absurd hm List.not_mem_nil, fun _ hm => absurd hm List.not_mem_nil,
      Desc.nil, fun _ hm => absurd hm List.not_mem_nil⟩ h

/-! ### Regions of RCU protection and scheduled evaluations -/

/-- [saferecl.rcu.general]/4: a region of RCU protection on a domain starts
with a `lock` on the domain and ends with its corresponding `unlock`. -/
structure Region (tr : Trace) where
  /-- The `lock` opening the region. -/
  start : Nat
  /-- The `unlock` closing it. -/
  stop : Nat
  /-- `end` corresponds to `start`. -/
  corr : Corresponds tr start stop

theorem Region.start_lt_end {tr : Trace} (R : Region tr) : R.start < R.stop := R.corr.lt
theorem Region.start_isLock {tr : Trace} (R : Region tr) : tr.isLock R.start = true :=
  R.corr.is_lock
theorem Region.end_isUnlock {tr : Trace} (R : Region tr) : tr.isUnlock R.stop = true :=
  R.corr.is_unlock

/-- Every pair of the stack pairing is a region. -/
def pairUp_region (tr : Trace) {ps} (h : pairUp tr = some ps) (p : Nat × Nat) (hp : p ∈ ps) :
    Region tr := ⟨p.1, p.2, pairUp_sound tr h p hp⟩

/-- The execution structure that [saferecl.rcu.general]/5–/6 refer to: an
execution plus the domain's `lock`/`unlock` invocations and scheduled
evaluations. -/
structure RcuExecution extends Execution where
  /-- The `lock`/`unlock` invocations of thread `t` on domain `d`, in sequenced order. -/
  trace : ThreadId → DomainId → Trace
  /-- The evaluation performing the `i`th invocation of the trace. -/
  traceEval : ThreadId → DomainId → Nat → Eval
  /-- The domain of an evaluation that operates on a domain. -/
  dom : Eval → Option DomainId
  /-- Whether an evaluation is a `lock` invocation. -/
  isLock : Eval → Bool
  /-- Whether an evaluation is an `unlock` invocation. -/
  isUnlock : Eval → Bool
  /-- `schedules E F = some d`: evaluation `E` scheduled the evaluation `F` in domain `d`. -/
  schedules : Eval → Eval → Option DomainId
  /-- How many times an evaluation has been evaluated. -/
  evaluations : Eval → Nat
  /-- Trace positions are evaluations of the right thread on the right domain, with the recorded kind. -/
  trace_ok : ∀ t d i e, (trace t d)[i]? = some e →
    thread (traceEval t d i) = t ∧ dom (traceEval t d i) = some d ∧
      (e == DomEvent.lock → isLock (traceEval t d i) = true) ∧
      (e == DomEvent.unlock → isUnlock (traceEval t d i) = true)
  /-- Later trace positions are sequenced after earlier ones ([intro.seq]). -/
  trace_sb : ∀ t d i j, i < j → sb (traceEval t d i) (traceEval t d j) = true
  /-- [saferecl.rcu.general]/6: each scheduled evaluation is evaluated at most once. -/
  scheduled_atMostOnce : ∀ E F d, schedules E F = some d → evaluations F ≤ 1

/-- The `lock` evaluation opening a region, in an execution. -/
def RcuExecution.regionStart (x : RcuExecution) (t : ThreadId) (d : DomainId)
    (R : Region (x.trace t d)) : Eval := x.traceEval t d R.start

/-- The `unlock` evaluation closing a region, in an execution. -/
def RcuExecution.regionEnd (x : RcuExecution) (t : ThreadId) (d : DomainId)
    (R : Region (x.trace t d)) : Eval := x.traceEval t d R.stop

/-- [saferecl.rcu.general]/5: given a region of RCU protection `R` on a
domain `dom` and an evaluation `E` that scheduled another evaluation `F` in
`dom`, if `E` does not strongly happen before the start of `R`, the end of `R`
strongly happens before evaluating `F`. -/
def RcuProtection (x : RcuExecution) : Prop :=
  ∀ (t : ThreadId) (d : DomainId) (R : Region (x.trace t d)) E F d',
    x.schedules E F = some d' → d' = d →
      x.StronglyHappensBefore E (x.regionStart t d R) ∨
        x.StronglyHappensBefore (x.regionEnd t d R) F

/-- [saferecl.rcu.general]/6: the evaluation of a scheduled evaluation is
potentially concurrent with any other scheduled evaluation. -/
def ScheduledPotentiallyConcurrent (x : RcuExecution) : Prop :=
  ∀ E1 F1 E2 F2, x.schedules E1 F1 ≠ none → x.schedules E2 F2 ≠ none → F1 ≠ F2 →
    x.PotentiallyConcurrent F1 F2

/-- If a region `R` is open when `E` schedules `F` in its domain (`E` is
sequenced after `R`'s lock), then `E` does not strongly happen before the
start of `R`, so the end of `R` strongly happens before `F`. -/
theorem protection_of_open_region (x : RcuExecution) (hp : RcuProtection x)
    {t : ThreadId} {d : DomainId} {R : Region (x.trace t d)} {E F : Eval}
    (hs : x.schedules E F = some d)
    (hseq : x.sb (x.regionStart t d R) E = true) :
    x.StronglyHappensBefore (x.regionEnd t d R) F := by
  rcases hp t d R E F d hs rfl with h | h
  · exfalso
    have h1 := x.sb_shb _ _ hseq
    have h2 := x.shb_irrefl E
    exact absurd (x.shb_trans _ _ _ h h1) (by rw [h2]; simp)
  · exact h

/-! ### Checks -/

/-- `lock`, `lock`, `unlock`, `unlock`: the inner region closes first. -/
example : pairUp [.lock, .lock, .unlock, .unlock] = some [(1, 2), (0, 3)] := by decide

/-- An `unlock` without an open `lock` is not a trace of well-formed regions. -/
example : pairUp [.unlock] = none := by decide
example : pairUp [.lock, .unlock, .unlock] = none := by decide

/-- A `lock` left open at the end. -/
example : pairUp [.lock, .unlock, .lock] = none := by decide

/-- Adjacent regions. -/
example : pairUp [.lock, .unlock, .lock, .unlock] = some [(0, 1), (2, 3)] := by decide

/-- The outer case: position 0 corresponds to position 1 (no other lock
between). -/
example : Corresponds [.lock, .unlock] 0 1 := by
  refine Corresponds.outer (by decide) (by simp [Trace.isLock]) (by simp [Trace.isUnlock]) ?_
  intro k hk1 hk2
  simp [Trace.isLock]
  omega

/-- Nested: position 0 corresponds to position 3 because the intermediate
unlock 2 corresponds to lock 1. -/
example : Corresponds [.lock, .lock, .unlock, .unlock] 0 3 := by
  refine Corresponds.nested (by decide) (by simp [Trace.isLock]) (by simp [Trace.isUnlock]) ?_
  intro U2 h1 h2 hU2
  rcases Nat.lt_or_ge U2 2 with hlt | hge
  · have h1' : U2 = 1 := Nat.le_antisymm (by omega) (by omega)
    subst h1'
    simp [Trace.isUnlock] at hU2
  · have h2' : U2 = 2 := Nat.le_antisymm (by omega) (by omega)
    subst h2'
    exact ⟨1, by decide, by decide, by simp [Trace.isLock],
      Corresponds.outer (by decide) (by simp [Trace.isLock]) (by simp [Trace.isUnlock])
        (fun k hk1 hk2 => by simp [Trace.isLock]; omega)⟩

/-- Nothing corresponds backwards. -/
example : ¬ Corresponds [.lock, .unlock] 1 0 := by
  rw [corresponds_iff]; simp

/-- All pairs of a trace correspond (soundness, made concrete). -/
example : ∀ p ∈ [(1, 2), (0, 3)], Corresponds [.lock, .lock, .unlock, .unlock] p.1 p.2 :=
  pairUp_sound _ (show pairUp [.lock, .lock, .unlock, .unlock] = some [(1, 2), (0, 3)] by decide)

end CppStd.Threads.Part08
