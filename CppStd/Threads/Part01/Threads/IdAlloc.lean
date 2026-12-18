import CppStd.Threads.Part01.Threads.Components

/-!
# [thread.thread.id] Reuse of ids of terminated threads, and use as container keys
-/

namespace CppStd.Threads.Part01

/-! ## [thread.thread.id]/3: reusing the ids of terminated threads -/

/-- [thread.thread.id]/3: whether a thread of execution is live, or has
terminated and can no longer be joined. -/
inductive Lifecycle where
  /-- Running, or terminated but still joinable through a `thread` object. -/
  | live
  /-- Terminated, and no `thread` object represents it any longer (it has
  been joined or detached, [thread.thread.member]/5, /8). -/
  | terminated
  deriving Repr, DecidableEq, Inhabited

/-- A thread of execution of the program, by number, with its `thread::id`
and lifecycle. -/
structure IdEntry where
  /-- The thread of execution. -/
  thread : Nat
  /-- Its `thread::id`. -/
  id : ThreadId
  /-- Whether it is live or can no longer be joined. -/
  life : Lifecycle
  deriving Repr, DecidableEq

/-- [thread.thread.id]/1, /3: the assignment of `thread::id` values to the
threads of execution that exist at one point of the execution. -/
abbrev IdState := List IdEntry

/-- [thread.thread.id]/1: initially there is no thread of execution. -/
def IdState.init : IdState := []

/-- [thread.thread.id]/1, /3: invariants of an id assignment: each thread of
execution is recorded once, no id is the default id, and two distinct threads
of execution never share an id (a terminated thread's id ceases to be recorded
as soon as it is reused). -/
def IdState.Invariant (s : IdState) : Prop :=
  (∀ e ∈ s, e.id ≠ ThreadId.none) ∧
    (∀ e ∈ s, ∀ f ∈ s, e.thread = f.thread → e = f) ∧
    (∀ e ∈ s, ∀ f ∈ s, e.thread ≠ f.thread → e.id ≠ f.id)

/-- Decidable form of `IdState.Invariant`. -/
def IdState.invariantCheck (s : IdState) : Bool :=
  s.all (fun e => !(e.id == ThreadId.none) &&
    s.all (fun f => !(e.thread == f.thread) || (e == f)) &&
    s.all (fun f => (e.thread == f.thread) || !(e.id == f.id)))

/-- `(a == b) = false` expresses inequality. -/
theorem beq_false_iff_ne {α : Type} [DecidableEq α] (a b : α) : (a == b) = false ↔ a ≠ b := by simp

theorem IdState.invariantCheck_iff (s : IdState) : s.invariantCheck = true ↔ s.Invariant := by
  simp only [IdState.invariantCheck, IdState.Invariant, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_false_iff_ne, beq_iff_eq]
  constructor
  · intro hall
    refine ⟨fun e he => (hall e he).1.1, fun e he f hf hef => ?_, fun e he f hf hef => ?_⟩
    · rcases (hall e he).1.2 f hf with h | h
      · exact absurd hef h
      · exact h
    · rcases (hall e he).2 f hf with h | h
      · exact absurd h hef
      · exact h
  · rintro ⟨h1, h2, h3⟩ e he
    refine ⟨⟨h1 e he, fun f hf => ?_⟩, fun f hf => ?_⟩
    · rcases Classical.em (e.thread = f.thread) with hef | hef
      · exact Or.inr (h2 e he f hf hef)
      · exact Or.inl hef
    · rcases Classical.em (e.thread = f.thread) with hef | hef
      · exact Or.inl hef
      · exact Or.inr (h3 e he f hf hef)

/-- [thread.thread.id]/1, /3: `i` is a valid id for a newly created thread of
execution in state `s` when it is not the default id and, if some existing
thread of execution already has it, that thread has terminated and can no
longer be joined (the library *may reuse* such a value, paragraph 3). -/
def ValidFreshId (s : IdState) (i : ThreadId) : Prop :=
  i ≠ ThreadId.none ∧ ∀ e ∈ s, e.id = i → e.life = .terminated

/-- Decidable form of `ValidFreshId`. -/
def validFreshIdCheck (s : IdState) (i : ThreadId) : Bool :=
  !(i == ThreadId.none) && s.all (fun e => !(e.id == i) || e.life == .terminated)

theorem validFreshIdCheck_iff (s : IdState) (i : ThreadId) :
    validFreshIdCheck s i = true ↔ ValidFreshId s i := by
  simp only [validFreshIdCheck, ValidFreshId, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_false_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hei => ?_⟩
    rcases h2 e he with h | h
    · exact absurd hei h
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he => ?_⟩
    rcases Classical.em (e.id = i) with hei | hei
    · exact Or.inr (h2 e he hei)
    · exact Or.inl hei

/-- [thread.thread.id]/1: a valid fresh id differs from the id of every live
thread of execution. -/
theorem validFreshId_noLive {s : IdState} {i : ThreadId} (h : ValidFreshId s i) :
    i ≠ ThreadId.none ∧ ∀ e ∈ s, e.id = i → e.life ≠ Lifecycle.live :=
  ⟨h.1, fun e he hei hl => by have := h.2 e he hei; rw [hl] at this; cases this⟩

/-- [thread.thread.id]/3: creating the thread of execution number `m` with
the fresh id `i`: the new thread is live, and a terminated thread whose id is
reused disappears from the assignment (nothing can refer to it any more). -/
def IdState.create (s : IdState) (m : Nat) (i : ThreadId) : IdState :=
  ⟨m, i, .live⟩ :: s.filter (fun e => !(e.thread == m) && !(e.id == i))

/-- [thread.thread.id]/3: the thread of execution number `m` has terminated. -/
def IdState.terminate (s : IdState) (m : Nat) : IdState :=
  s.map (fun e => if e.thread == m then ⟨e.thread, e.id, .terminated⟩ else e)

theorem IdState.init_invariant : IdState.Invariant IdState.init := by
  refine ⟨fun e he => absurd he (by simp [IdState.init]), fun e he => absurd he (by simp [IdState.init]),
    fun e he => absurd he (by simp [IdState.init])⟩

/-- [thread.thread.id]/1, /3: creating a thread with a valid fresh id
preserves the invariants of the id assignment. -/
theorem IdState.create_preserves_invariant {s : IdState} (m : Nat) (i : ThreadId)
    (h : s.Invariant) (hv : ValidFreshId s i) : (s.create m i).Invariant := by
  have hmem : ∀ e ∈ s.filter (fun e => !(e.thread == m) && !(e.id == i)), e ∈ s ∧ e.thread ≠ m ∧ e.id ≠ i := by
    intro e he
    rw [List.mem_filter] at he
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff_ne] at he
    exact ⟨he.1, he.2.1, he.2.2⟩
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_, fun e he f hf hef => ?_⟩
  · rcases List.mem_cons.mp he with he | he
    · subst he; exact hv.1
    · exact h.1 e (hmem e he).1
  · rcases List.mem_cons.mp he with he | he
    · rcases List.mem_cons.mp hf with hf | hf
      · subst he; subst hf; rfl
      · subst he
        have hef' : m = f.thread := hef
        exact absurd hef'.symm (hmem f hf).2.1
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf
        have hef' : e.thread = m := hef
        exact absurd hef' (hmem e he).2.1
      · exact h.2.1 e (hmem e he).1 f (hmem f hf).1 hef
  · rcases List.mem_cons.mp he with he | he
    · rcases List.mem_cons.mp hf with hf | hf
      · subst he; subst hf; exact absurd rfl hef
      · subst he
        exact fun hc => (hmem f hf).2.2 hc.symm
    · rcases List.mem_cons.mp hf with hf | hf
      · subst hf
        exact fun hc => (hmem e he).2.2 hc
      · exact h.2.2 e (hmem e he).1 f (hmem f hf).1 hef

/-- [thread.thread.id]/3: termination preserves the invariants of the id
assignment. -/
theorem IdState.terminate_preserves_invariant (m : Nat) {s : IdState} (h : s.Invariant) :
    (s.terminate m).Invariant := by
  have hmem : ∀ e ∈ s.terminate m, ∃ f ∈ s, e = if f.thread == m then ⟨f.thread, f.id, .terminated⟩ else f := by
    intro e he
    rcases List.mem_map.mp he with ⟨f, hf, hfe⟩
    exact ⟨f, hf, hfe.symm⟩
  have hthr : ∀ e ∈ s.terminate m, ∃ f ∈ s, e.thread = f.thread ∧ e.id = f.id := by
    intro e he
    obtain ⟨g, hg, hge⟩ := hmem e he
    rw [hge]
    refine ⟨g, hg, ?_, ?_⟩ <;> split <;> rfl
  refine ⟨fun e he => ?_, fun e he f hf hef => ?_, fun e he f hf hef => ?_⟩
  · obtain ⟨g, hg, hge⟩ := hmem e he
    rw [hge]
    split
    · exact h.1 g hg
    · exact h.1 g hg
  · obtain ⟨g, hg, hge⟩ := hmem e he
    obtain ⟨k, hk, hke⟩ := hmem f hf
    have hgt : g.thread = k.thread := by
      rw [hge, hke] at hef
      split at hef <;> split at hef <;> simp_all
    have hgf : g = k := h.2.1 g hg k hk hgt
    rw [hge, hke, hgf]
  · obtain ⟨g, hg, hgt⟩ := hthr e he
    obtain ⟨k, hk, hkt⟩ := hthr f hf
    have hgk : g.thread ≠ k.thread := fun hc => hef (hgt.1.trans (hc.trans hkt.1.symm))
    rw [hgt.2, hkt.2]
    exact h.2.2 g hg k hk hgk

/-! ### Id allocation -/

/-- [thread.thread.id]/3: the smallest number `≤ b` whose id `.thread n` is
not used, given that every used number is below `b`. -/
def firstFree (used : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => if used 0 then 1 + firstFree (fun n => used (n + 1)) b else 0

theorem firstFree_le (used : Nat → Bool) (b : Nat) : firstFree used b ≤ b := by
  revert used
  induction b with
  | zero => intro used; exact Nat.le_refl _
  | succ b ih =>
    intro used
    simp only [firstFree]
    split
    · have := ih (fun n => used (n + 1))
      omega
    · exact Nat.zero_le _

theorem firstFree_unused (used : Nat → Bool) (b : Nat) (hb : ∀ n, used n = true → n < b) :
    used (firstFree used b) = false := by
  revert hb used
  induction b with
  | zero =>
    intro used hb
    cases h0 : used 0 with
    | true => exact absurd (hb 0 h0) (Nat.not_lt_zero 0)
    | false => exact h0
  | succ b ih =>
    intro used hb
    simp only [firstFree]
    split
    · rename_i h0
      have ih' := ih (fun n => used (n + 1)) (fun n hn => Nat.succ_lt_succ_iff.mp (hb (n + 1) hn))
      rw [Nat.add_comm]
      exact ih'
    · rename_i h0
      cases h1 : used 0 with
      | true => exact absurd h1 h0
      | false => rfl

/-- [thread.thread.id]/3: the id `.thread n` is used by some recorded thread
of execution. -/
def IdState.usesId (s : IdState) (n : Nat) : Bool := s.any (fun e => e.id == .thread n)

/-- [thread.thread.id]/3: an allocator that never reuses ids: the smallest
unused id below `b`. -/
def IdState.nextIdNoReuse (s : IdState) (b : Nat) : ThreadId := .thread (firstFree s.usesId b)

/-- The strengthened validity of an id that no recorded thread of execution
holds, terminated or not. -/
def ValidFreshIdNoReuse (s : IdState) (i : ThreadId) : Prop :=
  i ≠ ThreadId.none ∧ ∀ e ∈ s, e.id ≠ i

theorem validFreshIdNoReuse_iff (s : IdState) (i : ThreadId) :
    ValidFreshIdNoReuse s i ↔ i ≠ ThreadId.none ∧ ∀ n, i = .thread n → s.usesId n = false := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    simp only [IdState.usesId]
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨e, he, hei⟩
    exact h2 e he ((beq_iff_eq.mp hei).trans hn.symm)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun e he hei => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, e.id = .thread k := by
      cases h : e.id with
      | none => exact absurd (hei.symm.trans h) h1
      | thread k => exact ⟨k, rfl⟩
    have hn : i = .thread k := hei.symm.trans hk
    have := h2 k hn
    simp only [IdState.usesId] at this
    rw [← Bool.not_eq_true, List.any_eq_true] at this
    exact this ⟨e, he, by simp [hk]⟩

/-- [thread.thread.id]/3: an id valid without reuse is valid under the
permission to reuse ids of terminated threads. -/
theorem validFreshIdNoReuse_valid {s : IdState} {i : ThreadId} (h : ValidFreshIdNoReuse s i) :
    ValidFreshId s i :=
  ⟨h.1, fun e he hei => absurd hei (h.2 e he)⟩

/-- [thread.thread.id]/3: the non-reusing allocator returns a valid id. -/
theorem IdState.nextIdNoReuse_valid (s : IdState) (b : Nat) (hb : ∀ n, s.usesId n = true → n < b) :
    ValidFreshIdNoReuse s (s.nextIdNoReuse b) := by
  refine ⟨ThreadId.thread_ne_none _, ?_⟩
  intro e he
  have h := (validFreshIdNoReuse_iff s (.thread (firstFree s.usesId b))).mpr
    ⟨ThreadId.thread_ne_none _, fun n hn => by
      simp only [ThreadId.thread.injEq] at hn
      subst hn
      exact firstFree_unused s.usesId b hb⟩
  exact h.2 e he

/-- [thread.thread.id]/3: the entry describes a thread that has terminated
and can no longer be joined. -/
def IdEntry.isTerminated (e : IdEntry) : Bool := e.life == .terminated

/-- [thread.thread.id]/3: the id of a terminated thread that can no longer be
joined, if the state records one; the library may reuse it. -/
def IdState.reusableId (s : IdState) : Option ThreadId :=
  (s.find? IdEntry.isTerminated).map (·.id)

/-- [thread.thread.id]/3: an allocator that may reuse ids: the id of a
terminated thread if there is one, otherwise an unused id below `b`. -/
def IdState.nextId (s : IdState) (b : Nat) : ThreadId :=
  match s.reusableId with
  | some i => i
  | none => s.nextIdNoReuse b

theorem IdState.nextIdNoReuse_eq_usesId (s : IdState) (n : Nat) :
    s.nextIdNoReuse n = .thread (firstFree s.usesId n) := rfl

/-- [thread.thread.id]/3: the reusing allocator returns a valid id, and the id
it returns is either unused or the id of a terminated thread. -/
theorem IdState.nextId_valid (s : IdState) (b : Nat) (h : s.Invariant)
    (hb : ∀ n, s.usesId n = true → n < b) : ValidFreshId s (s.nextId b) := by
  rw [IdState.nextId, IdState.reusableId]
  cases hf : s.find? IdEntry.isTerminated with
  | none => exact validFreshIdNoReuse_valid (s.nextIdNoReuse_valid b hb)
  | some e =>
    simp only [Option.map_some]
    have hmem : e ∈ s := List.mem_of_find?_eq_some hf
    have hterm : e.life = Lifecycle.terminated := beq_iff_eq.mp (show IdEntry.isTerminated e = true from List.find?_some hf)
    refine ⟨h.1 e hmem, fun f hf' hfi => ?_⟩
    have hsame : f = e :=
      Classical.byContradiction fun hne => h.2.2 f hf' e hmem (fun hte => hne (h.2.1 f hf' e hmem hte)) hfi
    rw [hsame]
    exact hterm

/-- [thread.thread.id]/3: in a state with a terminated thread, the reusing
allocator returns the id of some terminated thread. -/
theorem IdState.nextId_reuses (s : IdState) (b : Nat) (hex : ∃ e ∈ s, e.life = .terminated) :
    ∃ e ∈ s, e.life = .terminated ∧ s.nextId b = e.id := by
  rw [IdState.nextId, IdState.reusableId]
  cases hf : s.find? IdEntry.isTerminated with
  | none =>
    exfalso
    obtain ⟨e, he, ht⟩ := hex
    have hne := (show ∀ x ∈ s, ¬ IdEntry.isTerminated x = true from List.find?_eq_none.mp hf) e he
    exact hne (by simp [IdEntry.isTerminated, ht])
  | some e =>
    simp only [Option.map_some]
    exact ⟨e, List.mem_of_find?_eq_some hf, beq_iff_eq.mp (show IdEntry.isTerminated e = true from List.find?_some hf), rfl⟩

/-! ### "Can no longer be joined" and the `thread` model -/

/-- [thread.thread.id]/3, [thread.thread.class.general]/1: the heap `h` and the
id assignment `s` are consistent when every thread of execution a `thread`
object represents is live in `s`. -/
def Consistent (h : ThreadHeap) (s : IdState) : Prop :=
  ∀ i n, h i = ⟨.thread n⟩ → ∃ e ∈ s, e.id = .thread n ∧ e.life = .live

/-- [thread.thread.member]/5, /8: once every `thread` object that represented
a thread of execution has been joined or detached, the thread is detached:
no `thread` object represents it. -/
theorem joined_detaches (h : ThreadHeap) (n : Nat) :
    IsDetached (fun i => if (h i).id = .thread n then default else h i) n := by
  intro i
  show (if (h i).id = .thread n then (default : Thread) else h i) ≠ ⟨.thread n⟩
  split
  · next hid => intro hc; exact absurd hc (by simp [Thread.default_def])
  · next hne =>
    intro hc
    have hid : (h i).id = .thread n := by rw [hc]
    exact hne hid

/-- [thread.thread.id]/3: when the thread of execution number `m` (with id
`.thread n`, live in `s`) is no longer represented by any `thread` object, it
can no longer be joined: recording its termination keeps the heap and the id
assignment consistent. -/
theorem terminate_preserves_consistent (h : ThreadHeap) (s : IdState) (m n : Nat)
    (hc : Consistent h s) (hdet : IsDetached h n)
    (hm : ∀ e ∈ s, e.thread = m → e.id = .thread n ∧ e.life = .live) :
    Consistent h (s.terminate m) := by
  intro i k hik
  obtain ⟨e, he,heid, hel⟩ := hc i k hik
  by_cases hem : e.thread = m
  · have := hm e he hem
    rw [this.1] at heid
    have : n = k := by cases heid; rfl
    subst this
    exact absurd hik (hdet i)
  · refine ⟨e, ?_, heid, hel⟩
    show e ∈ List.map (fun e => if e.thread == m then ⟨e.thread, e.id, .terminated⟩ else e) s
    exact List.mem_map.mpr ⟨e, he, by simp [hem]⟩

/-! ### Checks -/

/-- [thread.thread.id]/3 example: thread 0 is created with id `thread 0`, then
terminates; the library may give its id to a new thread of execution. -/
def exampleState : IdState := IdState.terminate (IdState.create IdState.init 0 (.thread 0)) 0

#guard exampleState == [⟨0, .thread 0, .terminated⟩]
#guard exampleState.nextId 5 == .thread 0
#guard exampleState.nextIdNoReuse 5 == .thread 1
#guard IdState.init.nextId 5 == .thread 0
#guard (IdState.create exampleState 1 (exampleState.nextId 5)) = [⟨1, .thread 0, .live⟩]

example : exampleState.Invariant := (IdState.invariantCheck_iff _).mp (by decide)

example : ValidFreshId exampleState (.thread 0) := (validFreshIdCheck_iff _ _).mp (by decide)

example : ValidFreshId exampleState (exampleState.nextId 5) :=
  (validFreshIdCheck_iff _ _).mp (by decide)

example : (IdState.create exampleState 1 (.thread 0)).Invariant :=
  (IdState.invariantCheck_iff _).mp (by decide)

example : ¬ ValidFreshId (IdState.create IdState.init 0 (.thread 0)) (.thread 0) :=
  fun h => by
    have := h.2 ⟨0, .thread 0, .live⟩ (by decide) rfl
    cases this

/-! ## [thread.thread.id]/4: keys in associative containers -/

/-- [thread.thread.id]/7-8: the strict ordering induced by `operator<=>`:
`x < y` iff `compare P x y` is `less`. -/
def ThreadId.lt (P : ThreadId → ThreadId → Bool) (x y : ThreadId) : Bool :=
  ThreadId.compare P x y == .less

theorem ThreadId.lt_eq (P : ThreadId → ThreadId → Bool) (x y : ThreadId) :
    ThreadId.lt P x y = P x y := by
  simp only [ThreadId.lt, ThreadId.compare]
  cases P x y <;> cases P y x <;> simp

/-- [alg.sorting], [container.requirements]/... the ordering a key type must
supply for use in sorted associative containers: a strict weak ordering. -/
structure StrictWeakOrder (lt : ThreadId → ThreadId → Bool) : Prop where
  /-- Irreflexive. -/
  irrefl : ∀ x, lt x x = false
  /-- Transitive. -/
  trans : ∀ x y z, lt x y = true → lt y z = true → lt x z = true
  /-- Incomparability is transitive: if `x` is incomparable with `y` and `y`
  with `z`, then `x` is incomparable with `z`. -/
  incomp_trans : ∀ x y z, lt x y = false → lt y x = false → lt y z = false → lt z y = false →
    lt x z = false ∧ lt z x = false

theorem TotalOrdering.lt_irrefl {P : ThreadId → ThreadId → Bool} (hP : TotalOrdering P) (x : ThreadId) :
    ThreadId.lt P x x = false := by rw [ThreadId.lt_eq]; exact hP.irrefl x

theorem TotalOrdering.lt_trans {P : ThreadId → ThreadId → Bool} (hP : TotalOrdering P) (x y z : ThreadId) :
    ThreadId.lt P x y = true → ThreadId.lt P y z = true → ThreadId.lt P x z = true := by
  simp only [ThreadId.lt_eq]
  exact hP.trans x y z

theorem TotalOrdering.lt_incomp_eq {P : ThreadId → ThreadId → Bool} (hP : TotalOrdering P) (x y : ThreadId)
    (hxy : ThreadId.lt P x y = false) (hyx : ThreadId.lt P y x = false) : x = y := by
  by_cases h : x = y
  · exact h
  · simp only [ThreadId.lt_eq] at hxy hyx
    rcases hP.total x y h with h' | h'
    · rw [hxy] at h'; exact absurd h' (by simp)
    · rw [hyx] at h'; exact absurd h' (by simp)

/-- [thread.thread.id]/4: the ordering on `thread::id` induced by
`operator<=>` is a strict weak ordering, as required of the key type of
sorted associative containers. -/
theorem TotalOrdering.strictWeakOrder {P : ThreadId → ThreadId → Bool} (hP : TotalOrdering P) :
    StrictWeakOrder (ThreadId.lt P) := by
  refine ⟨hP.lt_irrefl, hP.lt_trans, fun x y z hxy hyx hyz hzy => ?_⟩
  have hxy' : x = y := hP.lt_incomp_eq x y hxy hyx
  have hyz' : y = z := hP.lt_incomp_eq y z hyz hzy
  subst hxy'
  subst hyz'
  exact ⟨hP.lt_irrefl x, hP.lt_irrefl x⟩

/-- [thread.thread.id]/4: insertion into a list sorted under a strict weak
ordering `lt` with equivalent keys identified: a key equivalent to one already
present is not inserted (`map::insert`); otherwise the key is placed before
the first key greater than it. -/
def insertOrdered {κ : Type} [DecidableEq κ] (lt : κ → κ → Bool) (x : κ) : List κ → List κ
  | [] => [x]
  | a :: l => if lt x a then x :: a :: l else if lt a x then a :: insertOrdered lt x l else a :: l

theorem allLt_insertOrdered {κ : Type} [DecidableEq κ] (lt : κ → κ → Bool) (z x : κ) :
    ∀ l, (∀ b ∈ l, lt z b = true) → lt z x = true → ∀ b ∈ insertOrdered lt x l, lt z b = true := by
  intro l
  induction l with
  | nil =>
    intro _ hx c hc
    rcases List.mem_cons.mp hc with hc | hc
    · subst hc; exact hx
    · exact absurd hc (by simp)
  | cons a l ih =>
    intro hall hx c hc
    simp only [insertOrdered] at hc
    split at hc
    · rcases List.mem_cons.mp hc with hc | hc
      · subst hc; exact hx
      · rcases List.mem_cons.mp hc with hc | hc
        · subst hc; exact hall _ List.mem_cons_self
        · exact hall c (List.mem_cons_of_mem _ hc)
    · split at hc
      · rcases List.mem_cons.mp hc with hc | hc
        · subst hc; exact hall _ List.mem_cons_self
        · exact ih (fun d hd => hall d (List.mem_cons_of_mem _ hd)) hx c hc
      · rcases List.mem_cons.mp hc with hc | hc
        · subst hc; exact hall _ List.mem_cons_self
        · exact hall c (List.mem_cons_of_mem _ hc)

theorem pairwise_insertOrdered {κ : Type} [DecidableEq κ] (lt : κ → κ → Bool)
    (ht : ∀ a b c, lt a b = true → lt b c = true → lt a c = true) (x : κ) :
    ∀ l, List.Pairwise (fun a b => lt a b = true) l →
      List.Pairwise (fun a b => lt a b = true) (insertOrdered lt x l) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.cons (fun b hb => absurd hb (by simp)) List.Pairwise.nil
  | cons a l ih =>
    intro hp
    have hall : ∀ b ∈ l, lt a b = true := (List.pairwise_cons.mp hp).1
    have hpw : List.Pairwise (fun a b => lt a b = true) l := (List.pairwise_cons.mp hp).2
    simp only [insertOrdered]
    split
    · next hxa =>
      refine List.Pairwise.cons (fun b hb => ?_) hp
      rcases List.mem_cons.mp hb with hb | hb
      · subst hb; exact hxa
      · exact ht x a b hxa (hall b hb)
    · split
      · next _ hax => exact List.Pairwise.cons (allLt_insertOrdered lt a x l hall hax) (ih hpw)
      · exact hp

theorem mem_insertOrdered {κ : Type} [DecidableEq κ] (lt : κ → κ → Bool)
    (heq : ∀ a b, lt a b = false → lt b a = false → a = b) (x y : κ) :
    ∀ l, y ∈ insertOrdered lt x l ↔ y = x ∨ y ∈ l := by
  intro l
  induction l with
  | nil => simp [insertOrdered]
  | cons a l ih =>
    simp only [insertOrdered]
    split
    · next hxa => simp only [List.mem_cons]
    · split
      · next hxa hax =>
        simp only [List.mem_cons]
        rw [ih]
        constructor
        · rintro (rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · rcases hy with rfl | hy
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hy)
        · rintro (rfl | rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy)
      · next hxa hax =>
        simp only [List.mem_cons]
        constructor
        · intro hy; exact Or.inr hy
        · rintro (hy | hy)
          · rw [Bool.not_eq_true] at hxa hax
            have hxa' : x = a := heq x a hxa hax
            exact Or.inl (hy.trans hxa')
          · exact hy

/-- [thread.thread.id]/4: a sorted associative container with `thread::id`
keys and values of type `V` (such as `std::map<thread::id, V>`), with entries
sorted by `operator<=>`. -/
structure IdKeyedMap (P : ThreadId → ThreadId → Bool) (V : Type) where
  /-- The key-value entries, strictly increasing in the key. -/
  entries : List (ThreadId × V)
  /-- Keys are strictly increasing under `operator<=>`. -/
  sorted : List.Pairwise (fun a b => ThreadId.lt P a.1 b.1 = true) entries

/-- [thread.thread.id]/4: the empty container. -/
def IdKeyedMap.empty (P : ThreadId → ThreadId → Bool) (V : Type) : IdKeyedMap P V :=
  ⟨[], List.Pairwise.nil⟩

/-- [thread.thread.id]/4: `map::insert`: inserts the key-value pair unless an
equivalent key is already present. -/
def IdKeyedMap.insert [DecidableEq V] (hP : TotalOrdering P) (m : IdKeyedMap P V) (x : ThreadId) (v : V) :
    IdKeyedMap P V :=
  ⟨insertOrdered (fun a b : ThreadId × V => ThreadId.lt P a.1 b.1) (x, v) m.entries,
    pairwise_insertOrdered _ (fun a b c h1 h2 => hP.lt_trans a.1 b.1 c.1 h1 h2) (x, v) m.entries m.sorted⟩

/-- [thread.thread.id]/4: lookup of the value stored under a key equivalent to
`x`. -/
def IdKeyedMap.lookup (P : ThreadId → ThreadId → Bool) (x : ThreadId) :
    List (ThreadId × V) → Option V
  | [] => none
  | (k, v) :: l => if ThreadId.lt P x k || ThreadId.lt P k x then IdKeyedMap.lookup P x l else some v

/-- [thread.thread.id]/4: a key not present in the container is found after
insertion. -/
theorem IdKeyedMap.lookup_insert {P : ThreadId → ThreadId → Bool} [DecidableEq V]
    (hirr : ∀ x, ThreadId.lt P x x = false) (x : ThreadId) (v : V) :
    ∀ l : List (ThreadId × V), IdKeyedMap.lookup P x l = none →
      IdKeyedMap.lookup P x (insertOrdered (fun a b : ThreadId × V => ThreadId.lt P a.1 b.1) (x, v) l) = some v := by
  intro l
  induction l with
  | nil => intro _; simp [insertOrdered, IdKeyedMap.lookup, hirr]
  | cons kv l ih =>
    obtain ⟨k, w⟩ := kv
    simp only [insertOrdered]
    split
    · next hxa =>
      have hx' := hirr x
      simp [IdKeyedMap.lookup, hx']
    · split
      · next hxa hax =>
        rw [Bool.not_eq_true] at hxa
        intro hl
        have hl' : IdKeyedMap.lookup P x l = none := by
          rw [IdKeyedMap.lookup, hxa, hax] at hl
          simpa using hl
        rw [IdKeyedMap.lookup, hxa, hax]
        simpa using ih hl'
      · next hxa hax =>
        rw [Bool.not_eq_true] at hxa
        rw [Bool.not_eq_true] at hax
        intro hl
        rw [IdKeyedMap.lookup, hxa, hax] at hl
        simp only [Bool.false_or] at hl
        exact absurd hl (by simp)

/-- [thread.thread.id]/4: inserting a key does not change the value stored
under a key inequivalent to it. -/
theorem IdKeyedMap.lookup_insert_other {P : ThreadId → ThreadId → Bool} [DecidableEq V]
    (x y : ThreadId) (hxy : ThreadId.lt P x y = true ∨ ThreadId.lt P y x = true) (v : V) :
    ∀ l : List (ThreadId × V),
      IdKeyedMap.lookup P y (insertOrdered (fun a b : ThreadId × V => ThreadId.lt P a.1 b.1) (x, v) l)
        = IdKeyedMap.lookup P y l := by
  intro l
  induction l with
  | nil =>
    simp only [insertOrdered, IdKeyedMap.lookup]
    rw [(Bool.or_eq_true _ _).mpr hxy.symm]
    rfl
  | cons kv l ih =>
    obtain ⟨k, w⟩ := kv
    simp only [insertOrdered]
    split
    · next hxa =>
      simp only [IdKeyedMap.lookup]
      rw [(Bool.or_eq_true _ _).mpr hxy.symm]
      rfl
    · split
      · next hxa hyx =>
        simp only [IdKeyedMap.lookup]
        split
        · next hcond => exact ih
        · next hcond => rfl
      · next hxa hyx => rfl

/-- [thread.thread.id]/4: inserting a key preserves the sortedness of the
container's entries. -/
theorem IdKeyedMap.insert_sorted [DecidableEq V] (hP : TotalOrdering P) (m : IdKeyedMap P V) (x : ThreadId) (v : V) :
    ((m.insert hP x v).entries).Pairwise (fun a b => ThreadId.lt P a.1 b.1 = true) :=
  (m.insert hP x v).sorted

/-- [thread.thread.id]/4: an example total ordering on `thread::id`: the
default id is least, and ids are ordered by their thread numbers. -/
def idOrdering : ThreadId → ThreadId → Bool
  | .thread a, .thread b => a < b
  | .none, .thread _ => true
  | _, _ => false

theorem idOrdering_total : TotalOrdering idOrdering := by
  refine ⟨fun x => by cases x <;> simp [idOrdering], fun x y hxy => ?_, fun x y z hxy hyz => ?_,
    fun x y hne => ?_⟩
  · cases x <;> cases y <;> simp_all [idOrdering] <;> omega
  · cases x <;> cases y <;> cases z <;> simp_all [idOrdering] <;> omega
  · cases x <;> cases y <;> simp_all [idOrdering] <;> omega

/- [thread.thread.id]/4 example: inserting ids into a sorted container keeps
them sorted and lets them be looked up. -/
#guard insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
    ((.thread 1 : ThreadId), ())
    (insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
      ((.thread 3 : ThreadId), ()) [((.thread 0 : ThreadId), ())]) =
  [(.thread 0, ()), (.thread 1, ()), (.thread 3, ())]

example : IdKeyedMap.lookup idOrdering (.thread 1)
    (insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
      ((.thread 1 : ThreadId), ())
      (insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
        ((.thread 3 : ThreadId), ()) [((.thread 0 : ThreadId), ())])) =
    some () := by decide

example : IdKeyedMap.lookup idOrdering (.thread 2)
    (insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
      ((.thread 1 : ThreadId), ())
      (insertOrdered (fun a b : ThreadId × Unit => ThreadId.lt idOrdering a.1 b.1)
        ((.thread 3 : ThreadId), ()) [((.thread 0 : ThreadId), ())])) =
    none := by decide

end CppStd.Threads.Part01
