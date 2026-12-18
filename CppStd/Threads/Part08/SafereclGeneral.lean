import CppStd.Core
import CppStd.Threads.Part08.Exec
import CppStd.Threads.Part08.Rcu
import CppStd.Threads.Part08.RcuBase
import CppStd.Threads.Part08.RcuDomain

/-!
# [saferecl.general]/1 and [saferecl.rcu.general]/1

The two introductory paragraphs of the subclause.

[saferecl.general]/1 says what [saferecl] contains (the safe-reclamation
techniques), what they are most frequently used for (resolving access-deletion
races) and nothing else. The techniques are data; an access-deletion race is a
data race between an access to an object and the evaluation that deletes it, and
the "straightforward resolution" is a theorem about the execution model: an
access made inside a region of RCU protection that is open when the deletion is
scheduled cannot race with the deletion.

[saferecl.rcu.general]/1 says that RCU is a synchronization mechanism (it
establishes happens-before edges between the end of a region and the
evaluations scheduled while it is open), that it does not provide mutual
exclusion (regions of different threads on one domain may overlap: shown by a
concrete execution satisfying the protection guarantee), and that it lets the
user schedule actions such as deletion at some later time (the scheduled
evaluation is evaluated after the end of every region open when it was
scheduled).
-/

namespace CppStd.Threads.Part08

/-! ## [saferecl.general]/1: the contents of the subclause -/

/-- [saferecl.general]/1: the safe-reclamation techniques that subclause
[saferecl] contains: read-copy update ([saferecl.rcu]) and hazard pointers
([saferecl.hp]). -/
inductive ReclamationTechnique where
  /-- Read-copy update, [saferecl.rcu]. -/
  | rcu
  /-- Hazard pointers, [saferecl.hp]. -/
  | hazardPointers
  deriving Repr, DecidableEq, Inhabited

/-- The header whose synopsis declares the technique's components. -/
def ReclamationTechnique.header : ReclamationTechnique → String
  | .rcu => "<rcu>"
  | .hazardPointers => "<hazard_pointer>"

/-- The subclause that specifies the technique. -/
def ReclamationTechnique.subclause : ReclamationTechnique → String
  | .rcu => "saferecl.rcu"
  | .hazardPointers => "saferecl.hp"

/-- [saferecl.general]/1: the contents of subclause [saferecl]. -/
def safereclContents : List ReclamationTechnique := [.rcu, .hazardPointers]

/-- Every technique of [saferecl] is listed in its contents, exactly once. -/
theorem mem_safereclContents (t : ReclamationTechnique) : t ∈ safereclContents := by
  cases t <;> decide

theorem safereclContents_nodup : safereclContents.Nodup := by decide

/-- The two techniques are declared by different headers. -/
theorem rcu_hazardPointers_headers : ReclamationTechnique.header .rcu ≠
    ReclamationTechnique.header .hazardPointers := by decide

/-! ### Access-deletion races -/

/-- [saferecl.general]/1: an access to the object `X` (whose memory location is
`objLoc X`): an evaluation that reads the location of `X` and does not modify
it. -/
structure AccessTo (x : Execution) (objLoc : Pointer → MemLoc) (X : Pointer) (a : Eval) : Prop where
  /-- The evaluation reads the location of `X`. -/
  loc : x.loc a = some (objLoc X)
  /-- It is a read, not a modification. -/
  reads : x.modifies a = false

/-- [saferecl.general]/1: the deletion of `X`: an evaluation at which the
deleter of `X` was invoked (`reclaimed X`). -/
def DeletionOf (reclaimed : Pointer → List Eval) (X : Pointer) (d : Eval) : Prop :=
  d ∈ reclaimed X

/-- [saferecl.general]/1: an access-deletion race on `X`: an access to `X` and
the deletion of `X` are potentially concurrent and neither happens before the
other ([intro.races]: a data race if the deletion's side effects conflict with
the read, which they do). -/
structure AccessDeletionRace (x : Execution) (objLoc : Pointer → MemLoc)
    (reclaimed : Pointer → List Eval) (X : Pointer) (a d : Eval) : Prop where
  /-- `a` accesses `X`. -/
  access : AccessTo x objLoc X a
  /-- `d` deletes `X`. -/
  deletion : DeletionOf reclaimed X d
  /-- The two evaluations are potentially concurrent. -/
  concurrent : x.PotentiallyConcurrent a d
  /-- Neither happens before the other. -/
  noHb : x.hb a d = false ∧ x.hb d a = false

/-- If the deletion happens after the access, there is no access-deletion
race. -/
theorem not_accessDeletionRace_of_hb {x : Execution} {objLoc : Pointer → MemLoc}
    {reclaimed : Pointer → List Eval} {X : Pointer} {a d : Eval}
    (h : x.hb a d = true) : ¬ AccessDeletionRace x objLoc reclaimed X a d :=
  fun r => by rw [r.noHb.1] at h; exact Bool.noConfusion h

/-- If the access happens after the deletion, there is no access-deletion race
either (the access sees a deleted object, which the reclamation techniques
prevent by other means, but it is not a race). -/
theorem not_accessDeletionRace_of_hb' {x : Execution} {objLoc : Pointer → MemLoc}
    {reclaimed : Pointer → List Eval} {X : Pointer} {a d : Eval}
    (h : x.hb d a = true) : ¬ AccessDeletionRace x objLoc reclaimed X a d :=
  fun r => by rw [r.noHb.2] at h; exact Bool.noConfusion h

/-- [saferecl.general]/1: the straightforward resolution of an access-deletion
race by RCU. A reader accesses `X` inside its region `R` of RCU protection on
`dom`; an updater `E` schedules the deletion `F` of `X` in `dom` while `R` is
open (sequenced after the `lock` of `R`). Then the access happens before the
deletion: the end of `R` strongly happens before `F` ([saferecl.rcu.general]/5),
and the access is sequenced before the end of `R`. -/
theorem access_in_open_region_happensBefore (x : RcuExecution) (hp : RcuProtection x)
    {t : ThreadId} {d : DomainId} {R : Region (x.trace t d)} {a E F : Eval}
    (hs : x.schedules E F = some d)
    (hopen : x.sb (x.regionStart t d R) E = true)
    (hinside : x.sb (x.regionStart t d R) a = true ∧ x.sb a (x.regionEnd t d R) = true) :
    x.hb a F = true := by
  have h1 : x.StronglyHappensBefore (x.regionEnd t d R) F :=
    protection_of_open_region x hp hs hopen
  have h2 : x.StronglyHappensBefore a (x.regionEnd t d R) := x.sb_shb _ _ hinside.2
  exact x.shb_hb _ _ (x.shb_trans _ _ _ h2 h1)

/-- [saferecl.general]/1: under the same hypotheses, the access `a` and the
deletion `F` of `X` are not an access-deletion race. -/
theorem open_region_resolves_access_deletion_race (x : RcuExecution) (hp : RcuProtection x)
    {t : ThreadId} {d : DomainId} {R : Region (x.trace t d)} {a E F : Eval}
    (objLoc : Pointer → MemLoc) (reclaimed : Pointer → List Eval) {X : Pointer}
    (hs : x.schedules E F = some d)
    (hopen : x.sb (x.regionStart t d R) E = true)
    (hinside : x.sb (x.regionStart t d R) a = true ∧ x.sb a (x.regionEnd t d R) = true) :
    ¬ AccessDeletionRace x.toExecution objLoc reclaimed X a F :=
  not_accessDeletionRace_of_hb (access_in_open_region_happensBefore x hp hs hopen hinside)

/-! ## [saferecl.rcu.general]/1: RCU is a synchronization mechanism, not mutual exclusion -/

/-- [saferecl.rcu.general]/1: "RCU does not provide mutual exclusion". A
mechanism provides mutual exclusion on a domain if the regions of RCU
protection of different threads on that domain cannot overlap: for any two, one
ends before the other starts (happens before). RCU guarantees no such thing. -/
def ProvidesMutualExclusion (x : RcuExecution) : Prop :=
  ∀ (t₁ t₂ : ThreadId) (d : DomainId) (R₁ : Region (x.trace t₁ d)) (R₂ : Region (x.trace t₂ d)),
    t₁ ≠ t₂ →
      x.HappensBefore (x.regionEnd t₁ d R₁) (x.regionStart t₂ d R₂) ∨
      x.HappensBefore (x.regionEnd t₂ d R₂) (x.regionStart t₁ d R₁)

/-- [saferecl.rcu.general]/1: two regions of one domain, in different threads,
that are open at the same time: neither ends before the other starts. -/
def OverlappingRegions (x : RcuExecution) (t₁ t₂ : ThreadId) (d : DomainId) : Prop :=
  ∃ R₁ : Region (x.trace t₁ d), ∃ R₂ : Region (x.trace t₂ d),
    t₁ ≠ t₂ ∧
      ¬ x.HappensBefore (x.regionEnd t₁ d R₁) (x.regionStart t₂ d R₂) ∧
      ¬ x.HappensBefore (x.regionEnd t₂ d R₂) (x.regionStart t₁ d R₁)

/-- A witness of overlapping regions: both threads are inside a region of
`d` at the same time. -/
theorem OverlappingRegions.mk {x : RcuExecution} {t₁ t₂ : ThreadId} {d : DomainId}
    (R₁ : Region (x.trace t₁ d)) (R₂ : Region (x.trace t₂ d)) (hne : t₁ ≠ t₂)
    (h₁ : ¬ x.HappensBefore (x.regionEnd t₁ d R₁) (x.regionStart t₂ d R₂))
    (h₂ : ¬ x.HappensBefore (x.regionEnd t₂ d R₂) (x.regionStart t₁ d R₁)) :
    OverlappingRegions x t₁ t₂ d := ⟨R₁, R₂, hne, h₁, h₂⟩

/-- Mutual exclusion is exactly the absence of overlapping regions. -/
theorem providesMutualExclusion_iff (x : RcuExecution) :
    ProvidesMutualExclusion x ↔ ∀ t₁ t₂ d, ¬ OverlappingRegions x t₁ t₂ d := by
  constructor
  · intro h t₁ t₂ d o
    obtain ⟨R₁, R₂, hne, hn1, hn2⟩ := o
    rcases h t₁ t₂ d R₁ R₂ hne with h1 | h2
    · exact hn1 h1
    · exact hn2 h2
  · intro h t₁ t₂ d R₁ R₂ hne
    rcases Classical.em (x.HappensBefore (x.regionEnd t₁ d R₁) (x.regionStart t₂ d R₂)) with
      hsol | hn1
    · exact Or.inl hsol
    · rcases Classical.em (x.HappensBefore (x.regionEnd t₂ d R₂) (x.regionStart t₁ d R₁)) with
        hsol | hn2
      · exact Or.inr hsol
      · exact absurd (OverlappingRegions.mk R₁ R₂ hne hn1 hn2) (h t₁ t₂ d)

/-! ### A concrete execution with overlapping regions -/

/-- [saferecl.rcu.general]/1: the user schedules a specified action `F` (in
the library: the deleter invocation `deleter(addressof(x))` of a retired
object `x`, [saferecl.rcu.base]/8, [saferecl.rcu.domain.func]/9, i.e. a
deletion) at some later time: evaluation `E` schedules `F` in domain `d`, and
`F` is evaluated later than `E`. -/
structure ScheduledLater (x : RcuExecution) (E F : Eval) (d : DomainId) : Prop where
  /-- `E` schedules `F` in `d`. -/
  scheduled : x.schedules E F = some d
  /-- `F` is evaluated later than `E`. -/
  later : x.hb E F = true

/-- Only one scheduled evaluation means at most one later evaluation per
scheduling evaluation in this model; the ordering is strict. -/
theorem ScheduledLater.ne {x : RcuExecution} {E F : Eval} {d : DomainId} (h : ScheduledLater x E F d) :
    E ≠ F := by
  intro he
  rw [he] at h
  have h2 := h.later
  rw [x.hb_irrefl F] at h2
  exact Bool.noConfusion h2

namespace RcuExample

/-- The threads of the example: even evaluations are thread 0, odd ones
thread 1. -/
def thread : Eval → ThreadId := fun e => e % 2

/-- Sequenced before: same thread, earlier position. -/
def sb : Eval → Eval → Bool := fun a b => (thread a == thread b) && decide (a < b)

/-- Thread 0 locks at 0 and unlocks at 2; thread 1 locks at 1 and unlocks at 3;
the updater (thread 1) schedules at 9; the scheduled evaluation is 10. Each
`unlock` synchronizes with the scheduled evaluation. -/
def sw : Eval → Eval → Bool := fun a b => (a = 2 || a = 3) && b = 10

/-- Happens before (and strongly happens before): sequenced before, or an edge
from inside the regions to the scheduled evaluation. -/
def hb : Eval → Eval → Bool :=
  fun a b => sb a b || (decide (a < 10) && decide (10 ≤ b))

theorem thread_mul_two (i : Nat) : thread (2 * i) = 0 := by
  simp [thread]

theorem thread_mul_two_add_one (i : Nat) : thread (2 * i + 1) = 1 := by
  simp [thread, Nat.add_mod]

theorem thread_add_two (n : Nat) : thread (n + 2) = thread n := by
  simp [thread]

theorem thread_add_even (k m : Nat) : thread (k + 2 * m) = thread k := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show k + 2 * (m + 1) = (k + 2 * m) + 2 from by omega, thread_add_two]
      exact ih

theorem sb_eq_true (a b : Nat) : sb a b = true ↔ thread a = thread b ∧ a < b := by
  simp [sb]

theorem hb_eq_true (a b : Nat) : hb a b = true ↔
    (thread a = thread b ∧ a < b) ∨ (a < 10 ∧ (10 : Nat) ≤ b) := by
  simp [hb, sb_eq_true]

theorem hb_trans' : ∀ a b c : Nat, hb a b → hb b c → hb a c := by
  intro a b c h1 h2
  rw [hb_eq_true] at h1 h2 ⊢
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inl ⟨h1a.trans h2a, Nat.lt_trans h1b h2b⟩
    · exact Or.inr ⟨Nat.lt_trans h1b h2a, Nat.le_trans h2b (Nat.le_refl c)⟩
  · rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inr ⟨h1a, Nat.le_trans h1b (Nat.le_of_lt h2b)⟩
    · exact Or.inr ⟨h1a, h2b⟩

theorem sb_irrefl' (a : Nat) : sb a a = false := by
  cases h : sb a a with
  | false => rfl
  | true => rw [sb_eq_true] at h; exact absurd h.2 (Nat.lt_irrefl a)

theorem hb_irrefl' (a : Nat) : hb a a = false := by
  cases h : hb a a with
  | false => rfl
  | true =>
      rw [hb_eq_true] at h
      rcases h with ⟨_, h⟩ | ⟨h, h'⟩
      · exact absurd h (Nat.lt_irrefl a)
      · omega

/-- The example execution: two threads with one region each on domain 0, and
one scheduled evaluation. -/
def execution : Execution where
  thread := thread
  signalHandler := fun _ => none
  sb := sb
  sw := sw
  hb := hb
  shb := hb
  loc := fun _ => none
  modifies := fun _ => false
  isAtomic := fun _ => false
  mo := fun _ _ => false
  observes := fun _ => none
  sb_irrefl := sb_irrefl'
  sb_trans := by
    intro a b c
    simp only [sb_eq_true]
    exact fun h1 h2 => ⟨h1.1.trans h2.1, Nat.lt_trans h1.2 h2.2⟩
  sb_hb := by intro a b h; simp only [hb_eq_true, sb_eq_true] at h ⊢; exact Or.inl h
  sw_hb := by
    intro a b h
    simp only [sw, Bool.and_eq_true] at h
    have hb : b = 10 := by simpa using h.2
    have ha : a = 2 ∨ a = 3 := by simpa using h.1
    subst hb
    rcases ha with rfl | rfl <;> decide
  hb_irrefl := hb_irrefl'
  hb_trans := hb_trans'
  sb_shb := by intro a b h; simp only [hb_eq_true, sb_eq_true] at h ⊢; exact Or.inl h
  shb_irrefl := hb_irrefl'
  shb_trans := hb_trans'
  shb_hb := fun _ _ h => h
  mo_sameLoc := by intro a b h; exact Bool.noConfusion h
  mo_irrefl := by intro a; rfl
  mo_trans := by intro a b c h _; exact Bool.noConfusion h
  mo_total := by intro a b _ _ hm _; exact Bool.noConfusion hm
  observes_loc := by intro a b h; simp at h

/-- Thread 0's and thread 1's invocations on domain 0: one region each. -/
def trace : ThreadId → DomainId → Trace := fun t d =>
  if d = 0 ∧ t ≤ 1 then [.lock, .unlock] else []

/-- The evaluation performing the `i`th invocation of thread `t`: even
evaluations for thread 0, odd ones for thread 1. -/
def traceEval : ThreadId → DomainId → Nat → Eval := fun t _ i => 2 * i + t

/-- Only `E = 9` schedules an evaluation: `F = 10`, in domain 0. -/
def schedules : Eval → Eval → Option DomainId := fun E F =>
  if E = 9 ∧ F = 10 then some 0 else none

/-- Every scheduled evaluation is evaluated at most once. -/
def evaluations : Eval → Nat := fun _ => 1

/-- The domain of every domain-related evaluation. -/
def dom : Eval → Option DomainId := fun _ => some 0

/-- The `lock` invocations: evaluations 0 and 1. -/
def isLock : Eval → Bool := fun e => e = 0 || e = 1

/-- The `unlock` invocations: evaluations 2 and 3. -/
def isUnlock : Eval → Bool := fun e => e = 2 || e = 3

/-- The positions of a two-invocation trace. -/
theorem mem_two {e : DomEvent} {i : Nat} (h : [DomEvent.lock, DomEvent.unlock][i]? = some e) :
    i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ m => simp at h

/-- Every region in the example is `(0, 1)` of a two-invocation trace, so its
lock is evaluation `t` and its unlock evaluation `t + 2`. -/
theorem region_shape (t : ThreadId) (d : DomainId) (R : Region (trace t d)) :
    t ≤ 1 ∧ d = 0 ∧ R.start = 0 ∧ R.stop = 1 := by
  have h1 := R.start_isLock
  have h2 := R.end_isUnlock
  simp only [Trace.isLock, Trace.isUnlock, beq_iff_eq] at h1 h2
  have main (ht : t ≤ 1) (hd : d = 0) : R.start = 0 ∧ R.stop = 1 := by
    simp [trace, hd, ht] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases mem_two h1 with h | h
      · exact h
      · rw [h] at h1; simp at h1
    · rcases mem_two h2 with h | h
      · rw [h] at h2; simp at h2
      · exact h
  cases t with
  | zero =>
      cases d with
      | zero =>
          exact ⟨Nat.zero_le 1, rfl, (main (Nat.zero_le 1) rfl).1, (main (Nat.zero_le 1) rfl).2⟩
      | succ n => simp [trace] at h1
  | succ n =>
      cases n with
      | zero =>
          cases d with
          | zero =>
              exact ⟨Nat.le_refl 1, rfl, (main (Nat.le_refl 1) rfl).1, (main (Nat.le_refl 1) rfl).2⟩
          | succ k => simp [trace] at h1
      | succ k => simp [trace] at h1

/-- The trace positions are evaluations of the right thread on the right
domain, with the recorded kind. -/
theorem trace_ok' : ∀ t d i e, (trace t d)[i]? = some e →
    thread (traceEval t d i) = t ∧ dom (traceEval t d i) = some d ∧
      (e == DomEvent.lock → isLock (traceEval t d i) = true) ∧
      (e == DomEvent.unlock → isUnlock (traceEval t d i) = true) := by
  intro t d i e h
  simp [trace] at h
  cases t with
  | zero =>
      cases d with
      | zero =>
          obtain rfl | rfl := mem_two h
          · simp at h; subst h; simp [traceEval, thread, dom, isLock, isUnlock]
          · simp at h; subst h; simp [traceEval, thread, dom, isLock, isUnlock]
      | succ n => exact absurd h (by simp)
  | succ n =>
      cases n with
      | zero =>
          cases d with
          | zero =>
              obtain rfl | rfl := mem_two h
              · simp at h; subst h; simp [traceEval, thread, dom, isLock, isUnlock]
              · simp at h; subst h; simp [traceEval, thread, dom, isLock, isUnlock]
          | succ k => exact absurd h (by simp)
      | succ k => simp at h

/-- Later trace positions are sequenced after earlier ones. -/
theorem trace_sb' : ∀ t d i j, i < j → sb (traceEval t d i) (traceEval t d j) = true := by
  intro t d i j h
  simp only [traceEval, sb_eq_true]
  cases t with
  | zero =>
      simp only [Nat.add_zero]
      exact ⟨by rw [thread_mul_two, thread_mul_two], by omega⟩
  | succ n =>
      cases n with
      | zero =>
          simp only [Nat.succ_eq_add_one, Nat.zero_add]
          exact ⟨by rw [thread_mul_two_add_one, thread_mul_two_add_one], by omega⟩
      | succ k =>
          have hth : thread (2 * i + (k + 2)) = thread (2 * j + (k + 2)) := by
            rw [show 2 * i + (k + 2) = (k + 2) + 2 * i from by omega,
              show 2 * j + (k + 2) = (k + 2) + 2 * j from by omega]
            rw [thread_add_even, thread_add_even]
          exact ⟨hth, by omega⟩

/-- The example as an RCU execution. -/
def rcuExecution : RcuExecution where
  toExecution := execution
  trace := trace
  traceEval := traceEval
  dom := dom
  isLock := isLock
  isUnlock := isUnlock
  schedules := schedules
  evaluations := evaluations
  trace_ok := trace_ok'
  trace_sb := trace_sb'
  scheduled_atMostOnce := fun _ _ _ _ => Nat.le_refl _

/-- Thread 0's region on domain 0. -/
def R0 : Region (trace 0 0) := ⟨0, 1, by unfold Corresponds; decide⟩

/-- Thread 1's region on domain 0. -/
def R1 : Region (trace 1 0) := ⟨0, 1, by unfold Corresponds; decide⟩

theorem regionEnd_R0 : rcuExecution.regionEnd 0 0 R0 = 2 := rfl
theorem regionStart_R0 : rcuExecution.regionStart 0 0 R0 = 0 := rfl
theorem regionEnd_R1 : rcuExecution.regionEnd 1 0 R1 = 3 := rfl
theorem regionStart_R1 : rcuExecution.regionStart 1 0 R1 = 1 := rfl

theorem hb_end_start : rcuExecution.hb 2 1 = false ∧ rcuExecution.hb 3 0 = false := by decide

/-- The two regions overlap: neither ends before the other starts. -/
theorem regions_overlap : OverlappingRegions rcuExecution 0 1 0 :=
  OverlappingRegions.mk R0 R1 (by decide) (by
    rw [regionEnd_R0, regionStart_R1]
    intro h
    exact absurd h (by
      show rcuExecution.hb 2 1 ≠ true
      rw [hb_end_start.1]; simp))
    (by
    rw [regionEnd_R1, regionStart_R0]
    intro h
    exact absurd h (by
      show rcuExecution.hb 3 0 ≠ true
      rw [hb_end_start.2]; simp))

/-- The example satisfies the protection guarantee [saferecl.rcu.general]/5:
the scheduled evaluation 10 strongly happens after the end of every region. -/
theorem protection : RcuProtection rcuExecution := by
  intro t d R E F d' hs hd
  rw [show rcuExecution.schedules E F = schedules E F from rfl] at hs
  simp only [schedules] at hs
  split at hs
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      have hd' : d' = 0 := (Option.some.inj hs).symm
      subst hd'
      obtain ⟨ht, rfl, hstart, hstop⟩ := region_shape t d R
      right
      have he : rcuExecution.regionEnd t 0 R = 2 * R.stop + t := rfl
      rw [he, hstop]
      show hb (2 * 1 + t) 10 = true
      rw [hb_eq_true]
      have hlt : t + 2 < 10 := Nat.lt_of_le_of_lt (Nat.add_le_add_right ht 2) (by decide : (3 : Nat) < 10)
      exact Or.inr ⟨by rw [Nat.add_comm 2 t]; exact hlt, Nat.le_refl 10⟩
  · simp at hs

/-- The example's scheduled evaluation is potentially concurrent with any other
scheduled evaluation ([saferecl.rcu.general]/6): there is only one. -/
theorem scheduledPotentiallyConcurrent : ScheduledPotentiallyConcurrent rcuExecution := by
  intro E₁ F₁ E₂ F₂ h₁ h₂ hne
  rw [show rcuExecution.schedules E₁ F₁ = schedules E₁ F₁ from rfl] at h₁
  rw [show rcuExecution.schedules E₂ F₂ = schedules E₂ F₂ from rfl] at h₂
  simp only [schedules] at h₁ h₂
  split at h₁
  · split at h₂
    · next h₁' h₂' =>
        obtain ⟨rfl, rfl⟩ := h₁'
        obtain ⟨rfl, rfl⟩ := h₂'
        exact absurd rfl hne
    · simp at h₂
  · simp at h₁

/-- [saferecl.rcu.general]/1: RCU does not provide mutual exclusion. The
example satisfies the protection guarantee and still has two overlapping
regions on the same domain. -/
theorem rcu_does_not_exclude : ¬ ProvidesMutualExclusion rcuExecution := by
  rw [providesMutualExclusion_iff]
  intro h
  exact h 0 1 0 regions_overlap

/-- [saferecl.rcu.general]/1: RCU is a synchronization mechanism. In the
example the end of each region happens before the scheduled evaluation. For
thread 1's region the ordering is not sequenced before (different threads) but
comes from the `unlock` synchronizing with the scheduled evaluation; for thread
0's region the evaluation is also sequenced after the `unlock`. -/
theorem synchronizes : rcuExecution.hb 3 10 = true ∧ rcuExecution.sb 3 10 = false ∧
    rcuExecution.sw 3 10 = true ∧ rcuExecution.hb 2 10 = true ∧ rcuExecution.sw 2 10 = true := by
  decide

/-- [saferecl.rcu.general]/1: the user schedules an action at some later time:
the scheduling evaluation `E = 9` happens before the scheduled evaluation
`F = 10`, and every region open when `E` schedules ends before `F`. -/
theorem scheduled_later : ScheduledLater rcuExecution 9 10 0 ∧
    rcuExecution.shb (rcuExecution.regionEnd 0 0 R0) 10 = true ∧
    rcuExecution.shb (rcuExecution.regionEnd 1 0 R1) 10 = true := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩ <;> decide

/-- The regions are open when `E = 9` schedules `F`: the `lock` of thread 1's
own region is sequenced before `E`; thread 0's region is not sequenced relative
to `E` (different threads), so its protection holds by the guarantee of the
model rather than by sequencing. -/
theorem regions_open : rcuExecution.schedules 9 10 = some 0 ∧
    rcuExecution.sb (rcuExecution.regionStart 0 0 R0) 9 = false ∧
    rcuExecution.sb (rcuExecution.regionStart 1 0 R1) 9 = true := by decide

/-- In the example, evaluation 9 schedules the deletion 10 in domain 0 at a
later time. -/
theorem scheduledLater : ScheduledLater rcuExecution 9 10 0 := ⟨by decide, by decide⟩

end RcuExample

end CppStd.Threads.Part08
