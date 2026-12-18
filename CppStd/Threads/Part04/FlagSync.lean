import CppStd.Threads.Part04.Flag

/-!
# [atomics.flag]/3, /17–27: synchronization operations, lock-freedom
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## The library functions of [atomics.flag] -/

/-- Every function of [atomics.flag]: the member functions of
`atomic_flag` ([atomics.flag]/1) and the non-member functions. -/
inductive FlagFunction where
  /-- `constexpr atomic_flag() noexcept` -/
  | ctor
  | test | test_and_set | clear | wait | notify_one | notify_all
  | atomic_flag_test | atomic_flag_test_explicit
  | atomic_flag_test_and_set | atomic_flag_test_and_set_explicit
  | atomic_flag_clear | atomic_flag_clear_explicit
  | atomic_flag_wait | atomic_flag_wait_explicit
  | atomic_flag_notify_one | atomic_flag_notify_all
  deriving Repr, DecidableEq, Inhabited

/-- The memory order a call uses: the default `memory_order::seq_cst`
([atomics.flag]/7, /18) or the explicit `order` argument. -/
def FlagFunction.order (f : FlagFunction) (explicit : MemoryOrder) : MemoryOrder :=
  match f with
  | .test | .test_and_set | .clear | .wait => .seq_cst
  | .atomic_flag_test | .atomic_flag_test_and_set | .atomic_flag_clear | .atomic_flag_wait => .seq_cst
  | _ => explicit

/-- The kind of operation a function performs on the flag; `none` for the
constructor and the notifying operations, which do not access the value. -/
def FlagFunction.opKind : FlagFunction → Option FlagOpKind
  | .test | .atomic_flag_test | .atomic_flag_test_explicit => some .test
  | .test_and_set | .atomic_flag_test_and_set | .atomic_flag_test_and_set_explicit => some .test_and_set
  | .clear | .atomic_flag_clear | .atomic_flag_clear_explicit => some .clear
  | .wait | .atomic_flag_wait | .atomic_flag_wait_explicit => some .wait
  | _ => none

/-- [atomics.wait]/2: the atomic waiting operations of [atomics.flag]:
`atomic_flag::wait`, `atomic_flag_wait` and `atomic_flag_wait_explicit`. -/
def FlagFunction.isAtomicWaitingOp : FlagFunction → Bool
  | .wait | .atomic_flag_wait | .atomic_flag_wait_explicit => true
  | _ => false

/-- [atomics.wait]/3: the atomic notifying operations of [atomics.flag]:
`atomic_flag::notify_one`, `atomic_flag::notify_all`, `atomic_flag_notify_one`
and `atomic_flag_notify_all`. -/
def FlagFunction.isAtomicNotifyingOp : FlagFunction → Bool
  | .notify_one | .notify_all | .atomic_flag_notify_one | .atomic_flag_notify_all => true
  | _ => false

/-- No function is both an atomic waiting operation and an atomic notifying
operation. -/
theorem FlagFunction.not_both (f : FlagFunction) :
    (f.isAtomicWaitingOp && f.isAtomicNotifyingOp) = false := by
  cases f <;> decide

/-- Exactly three functions of [atomics.flag] are atomic waiting operations. -/
theorem FlagFunction.waiting_ops :
    (List.filter (·.isAtomicWaitingOp)
      [FlagFunction.ctor, .test, .test_and_set, .clear, .wait, .notify_one, .notify_all,
        .atomic_flag_test, .atomic_flag_test_explicit, .atomic_flag_test_and_set,
        .atomic_flag_test_and_set_explicit, .atomic_flag_clear, .atomic_flag_clear_explicit,
        .atomic_flag_wait, .atomic_flag_wait_explicit, .atomic_flag_notify_one,
        .atomic_flag_notify_all]).length = 3 := by decide

/-! ## [atomics.flag]/17–22: `wait` -/

/-- *Expects* of `wait` ([atomics.flag]/19): `order` is `memory_order::relaxed`,
`memory_order::acquire` or `memory_order::seq_cst`. -/
def WaitSpec (_old : Bool) (order : MemoryOrder) : Precondition :=
  { holds := order.isLoadOrder = true }

/-- The loop of `wait(old)` ([atomics.flag]/20) run on the finite sequence
`obs` of the values observed by its successive evaluations of
`flag->test(order)`: `some n` if it returns after blocking `n` times (the
`(n+1)`-th observation differs from `old`), `none` if every observation equals
`old` and it is still blocked when the observations run out. -/
def waitModel (old : Bool) : List Bool → Option Nat
  | [] => none
  | v :: vs => if v != old then some 0 else (waitModel old vs).map (· + 1)

namespace waitModel

/-- A returning wait returns at an observation that differs from `old`, after
a number of blocking rounds smaller than the number of observations. -/
theorem returns_lt {old : Bool} : ∀ {obs : List Bool} {n : Nat}, waitModel old obs = some n → n < obs.length := by
  intro obs
  induction obs with
  | nil => intro n h; simp [waitModel] at h
  | cons v vs ih =>
    intro n h
    simp only [waitModel] at h
    by_cases hv : v = old
    · rw [ite_eq_right (by simp [hv])] at h
      cases n with
      | zero => simp at h
      | succ n =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, heq⟩ := h
        have := ih hm
        simp only [List.length_cons]
        omega
    · rw [ite_eq_left (by simp [hv])] at h
      cases n with
      | zero => simp only [List.length_cons]; omega
      | succ n => simp at h

/-- A returning wait returns at an observation that differs from `old`. -/
theorem returns_obs {old : Bool} : ∀ {obs : List Bool} {n : Nat}, waitModel old obs = some n →
    ∃ v, obs[n]? = some v ∧ v ≠ old := by
  intro obs
  induction obs with
  | nil => intro n h; simp [waitModel] at h
  | cons v vs ih =>
    intro n h
    simp only [waitModel] at h
    by_cases hv : v = old
    · rw [ite_eq_right (by simp [hv])] at h
      cases n with
      | zero => simp at h
      | succ n =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, heq⟩ := h
        obtain ⟨w, hw, hw'⟩ := ih hm
        have hm' : m = n := by omega
        subst hm'
        exact ⟨w, by simpa using hw, hw'⟩
    · rw [ite_eq_left (by simp [hv])] at h
      cases n with
      | zero => exact ⟨v, rfl, hv⟩
      | succ n => simp at h

/-- Before returning, a wait has observed `old` every time. -/
theorem returns_before {old : Bool} : ∀ {obs : List Bool} {n : Nat}, waitModel old obs = some n →
    ∀ m < n, obs[m]? = some old := by
  intro obs
  induction obs with
  | nil => intro n h; simp [waitModel] at h
  | cons v vs ih =>
    intro n h
    simp only [waitModel] at h
    by_cases hv : v = old
    · subst hv
      rw [ite_eq_right (by simp)] at h
      cases n with
      | zero => intro m hm; omega
      | succ n =>
        rw [Option.map_eq_some_iff] at h
        obtain ⟨m', hm', heq⟩ := h
        intro m hm
        cases m with
        | zero => rfl
        | succ m =>
          have := ih hm' m (by omega)
          simpa using this
    · rw [ite_eq_left (by simp [hv])] at h
      cases n with
      | zero => intro m hm; omega
      | succ n => simp at h

/-- A wait that has not returned has observed `old` every time. -/
theorem none_obs {old : Bool} : ∀ {obs : List Bool}, waitModel old obs = none → ∀ w ∈ obs, w = old := by
  intro obs
  induction obs with
  | nil => intro _ w hw; cases hw
  | cons v vs ih =>
    intro h w hw
    simp only [waitModel] at h
    by_cases hv : v = old
    · subst hv
      rw [ite_eq_right (by simp)] at h
      rcases List.mem_cons.mp hw with h' | h'
      · exact h' ▸ rfl
      · exact ih (Option.map_eq_none_iff.mp h) w h'
    · rw [ite_eq_left (by simp [hv])] at h; exact absurd h (by simp)

/-- A wait that returns at once observes a value different from `old`. -/
theorem returns_zero_iff {old : Bool} {obs : List Bool} :
    waitModel old obs = some 0 ↔ ∃ v vs, obs = v :: vs ∧ v ≠ old := by
  cases obs with
  | nil => simp [waitModel]
  | cons v vs =>
    simp only [waitModel]
    by_cases hv : v = old
    · simp [hv]
    · simp [hv]

end waitModel

/-- The draft's example semantics: `wait(true)` on a flag that is set, set,
then cleared returns after two blocking rounds. -/
example : waitModel true [true, true, false] = some 2 := by decide
example : waitModel false [true] = some 0 := by decide
example : waitModel true [true, true] = none := by decide

/-- *Effects* of `wait(old, order)` ([atomics.flag]/20): each round evaluates
`flag->test(order) != old`; if the result is `true` it returns, otherwise it
blocks until unblocked. Given the states `ss` the flag has in each round, the
observed values are `ss.map FlagState.toBool` ([atomics.flag]/9). -/
def waitObservations (ss : List FlagState) : List Bool := ss.map FlagState.toBool

/-- While the flag stays in a state equal to `old`, the wait keeps blocking:
the A-B-A problem of [atomics.wait]/1 aside, a wait never returns on an
observation of `old`. -/
theorem wait_blocks_while_unchanged {old : Bool} {ss : List FlagState}
    (h : ∀ s ∈ ss, s.toBool = old) : waitModel old (waitObservations ss) = none := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 : s.toBool = old := h s (List.mem_cons_self ..)
    have h2 : waitModel old (waitObservations ss) = none := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show waitModel old (waitObservations (s :: ss)) = none
    rw [waitObservations, List.map_cons, waitModel, h1, ite_eq_right (by simp)]
    exact congrArg _ h2

/-- `wait` is an atomic waiting operation ([atomics.flag]/21). -/
theorem wait_isWaitingOp : FlagFunction.wait.isAtomicWaitingOp = true := by decide

/-! ## Eligibility ([atomics.wait]/5) -/

/-- `X` precedes `Y` in the modification order `mo` (earlier modifications
first; [intro.races]/4). -/
def PrecedesIn (X Y : E) : List E → Prop
  | [] => False
  | e :: rest => (e = X ∧ Y ∈ rest) ∨ (e ≠ X ∧ PrecedesIn X Y rest)

theorem PrecedesIn.mem_fst {X Y : E} : ∀ {mo : List E}, PrecedesIn X Y mo → X ∈ mo := by
  intro mo
  induction mo with
  | nil => intro h; cases h
  | cons e rest ih =>
    intro h
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact h ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem PrecedesIn.mem_snd {X Y : E} : ∀ {mo : List E}, PrecedesIn X Y mo → Y ∈ mo := by
  intro mo
  induction mo with
  | nil => intro h; cases h
  | cons e rest ih =>
    intro h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_of_mem _ (ih h)

/-- The modification order is a total order, so precedence is transitive. -/
theorem PrecedesIn.trans {X Y Z : E} : ∀ {mo : List E}, mo.Nodup → PrecedesIn X Y mo →
    PrecedesIn Y Z mo → PrecedesIn X Z mo := by
  intro mo
  induction mo with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    intro hn h₁ h₂
    rcases List.nodup_cons.mp hn with ⟨hne, hnr⟩
    rcases h₁ with ⟨hX, hY⟩ | ⟨hneX, h₁⟩ <;> rcases h₂ with ⟨hY, hZ⟩ | ⟨hneY, h₂⟩
    · exact Or.inl ⟨hX, hZ⟩
    · exact Or.inl ⟨hX, mem_snd h₂⟩
    · exact absurd (hY.symm ▸ mem_snd h₁) hne
    · exact Or.inr ⟨hneX, ih hnr h₁ h₂⟩

/-- Nothing precedes itself in a modification order. -/
theorem PrecedesIn.irrefl {X : E} : ∀ {mo : List E}, mo.Nodup → ¬ PrecedesIn X X mo := by
  intro mo
  induction mo with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    intro hn h
    rcases List.nodup_cons.mp hn with ⟨hne, hnr⟩
    rcases h with ⟨hX, hXr⟩ | ⟨_, h⟩
    · exact hne (hX ▸ hXr)
    · exact ih hnr h

variable (ex : Exec E) [DecidableEq E]

/-- `X` precedes `Y` in the modification order of `M` ([intro.races]/4). -/
def PrecedesInModOrder (M : ObjectId) (X Y : E) : Prop := PrecedesIn X Y (ex.modOrder M)

/-- [atomics.wait]/5: a call `W` to an atomic waiting operation on `M` is
*eligible to be unblocked* by a call `N` to an atomic notifying operation on
`M` if there exist side effects `X` and `Y` on `M` such that the waiting
operation has blocked after observing the result of `X`, `X` precedes `Y` in
the modification order of `M`, and `Y` happens before the call to the
notifying operation. The waiting operation observes the result of `X` by
reading the value written by `X`. -/
def EligibleToBeUnblockedBy (W N : E) : Prop :=
  ∃ X Y, ex.readsFrom W = some X ∧ PrecedesInModOrder ex (ex.obj W) X Y ∧ HappensBefore ex Y N

/-- Eligibility requires that both the observed side effect and the later one
are modifications of the object in its modification order. -/
theorem EligibleToBeUnblockedBy.mem {W N : E} (h : EligibleToBeUnblockedBy ex W N) :
    ∃ X Y, X ∈ ex.modOrder (ex.obj W) ∧ Y ∈ ex.modOrder (ex.obj W) := by
  obtain ⟨X, Y, _, hp, _⟩ := h
  exact ⟨X, Y, PrecedesIn.mem_fst hp, PrecedesIn.mem_snd hp⟩

/-- In a modification order without duplicates, the side effect a waiting
operation has observed and the later side effect of an eligibility witness
([atomics.wait]/5) are distinct. -/
theorem observed_ne_later {W : E} (hn : (ex.modOrder (ex.obj W)).Nodup) :
    ∀ X Y, ex.readsFrom W = some X → PrecedesInModOrder ex (ex.obj W) X Y → X ≠ Y := by
  intro X Y _ hp he
  subst he
  exact PrecedesIn.irrefl hn hp

/-! ## [atomics.flag]/23–27: `notify_one` and `notify_all` -/

/-- *Effects* of `notify_one` ([atomics.flag]/24): unblocks the execution of
at least one atomic waiting operation eligible to be unblocked by this call,
if any such atomic waiting operations exist. -/
def NotifyOneEffect (eligible unblocked : List E) : Prop :=
  (∀ w ∈ unblocked, w ∈ eligible) ∧ (eligible ≠ [] → unblocked ≠ [])

/-- *Effects* of `notify_all` ([atomics.flag]/26): unblocks the execution of
all atomic waiting operations eligible to be unblocked by this call. -/
def NotifyAllEffect (eligible unblocked : List E) : Prop :=
  ∀ w, w ∈ unblocked ↔ w ∈ eligible

/-- Unblocking everyone eligible also unblocks at least one when someone is
eligible. -/
theorem NotifyAllEffect.notifyOne {eligible unblocked : List E} (h : NotifyAllEffect eligible unblocked) :
    NotifyOneEffect eligible unblocked := by
  refine ⟨fun w hw => (h w).mp hw, ?_⟩
  intro hne hun
  apply hne
  cases eligible with
  | nil => rfl
  | cons a l =>
    have ha : a ∈ unblocked := by apply (h a).mpr; simp
    rw [hun] at ha
    exact absurd ha (by simp)

/-- With nobody eligible, `notify_one` unblocks nothing. -/
theorem NotifyOneEffect.none {eligible unblocked : List E} (h : NotifyOneEffect eligible unblocked)
    (he : eligible = []) : unblocked = [] := by
  cases unblocked with
  | nil => rfl
  | cons w ws =>
    have hw : w ∈ eligible := h.1 w (List.mem_cons_self ..)
    rw [he] at hw
    exact absurd hw (by simp)

/-- Unblocking the whole eligible list satisfies both specifications. -/
theorem NotifyAllEffect.refl (eligible : List E) : NotifyAllEffect eligible eligible := fun _ => Iff.rfl

/-- Unblocking exactly the first eligible waiter satisfies `notify_one`. -/
theorem NotifyOneEffect.head (w : E) (eligible : List E) (hw : w ∈ eligible) :
    NotifyOneEffect eligible [w] := by
  refine ⟨fun x hx => ?_, fun _ h => by simp at h⟩
  rcases List.mem_cons.mp hx with h | h
  · exact h ▸ hw
  · exact absurd h (by simp)

/-- `notify_one` and `notify_all` are atomic notifying operations
([atomics.flag]/25, /27). -/
theorem notify_isNotifyingOp : FlagFunction.notify_one.isAtomicNotifyingOp = true ∧
    FlagFunction.notify_all.isAtomicNotifyingOp = true := by decide

end CppStd.Threads.Part04
