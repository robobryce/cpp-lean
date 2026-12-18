import CppStd.Modules.Part01.Common

/-!
# Reachability in a finite graph

A small library used for interface dependencies ([module.import]/10) and for
decl-reachability ([module.global.frag]/2): the set of nodes reachable from a
start set through a successor function on finitely many nodes, computed by
rounds, with a proof that it is exactly the inductive reachability relation.
-/

namespace CppStd.Modules.Part01

section
variable [DecidableEq α]

/-- Add `a` to the front unless already present. -/
def insertNew (a : α) (l : List α) : List α :=
  if a ∈ l then l else a :: l

theorem mem_insertNew {x a : α} {l : List α} :
    x ∈ insertNew a l ↔ x = a ∨ x ∈ l := by
  unfold insertNew
  by_cases h : a ∈ l
  · rw [if_pos h]
    constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx); exact h; exact hx
  · rw [if_neg h]; simp only [List.mem_cons]

theorem insertNew_nodup {a : α} {l : List α} (h : l.Nodup) : (insertNew a l).Nodup := by
  unfold insertNew
  by_cases hl : a ∈ l
  · rw [if_pos hl]; exact h
  · rw [if_neg hl]; exact List.nodup_cons.mpr ⟨hl, h⟩

/-- Folding `insertNew` over a list keeps the accumulator's members and adds
the members of the folded list. -/
theorem mem_foldr_insertNew {l : List α} {acc : List α} {x : α} :
    x ∈ List.foldr insertNew acc l ↔ x ∈ l ∨ x ∈ acc := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, mem_insertNew, ih]
    simp only [List.mem_cons, or_assoc]

theorem acc_subset_foldr_insertNew (l : List α) (acc : List α) :
    acc ⊆ List.foldr insertNew acc l := fun _ hx => (mem_foldr_insertNew.mpr (Or.inr hx))

theorem foldr_insertNew_nodup (l : List α) {acc : List α} (h : acc.Nodup) :
    (List.foldr insertNew acc l).Nodup := by
  induction l with
  | nil => exact h
  | cons _ l ih => rw [List.foldr_cons]; exact insertNew_nodup ih

/-- One step of a round: insert all successors of `y` into the accumulator. -/
def step (g : α → List α) (y : α) (acc : List α) : List α := List.foldr insertNew acc (g y)

/-- Folding a successor function `g` over a list adds the successors of the
members and keeps the accumulator. -/
theorem mem_foldr_step_imp (g : α → List α) (l acc : List α) {x : α}
    (h : x ∈ List.foldr (step g) acc l) : x ∈ acc ∨ ∃ y ∈ l, x ∈ g y := by
  induction l with
  | nil => exact Or.inl h
  | cons a l ih =>
    rw [List.foldr_cons, step] at h
    rcases mem_foldr_insertNew.mp h with h | h
    · exact Or.inr ⟨a, List.mem_cons_self, h⟩
    · rcases ih h with h | ⟨y, hy, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem (y := a) hy, hx⟩

/-- A successor of a member of the folded list is in the result. -/
theorem mem_foldr_step_of (g : α → List α) (l acc : List α) {y x : α}
    (hy : y ∈ l) (hx : x ∈ g y) : x ∈ List.foldr (step g) acc l := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
    rw [List.foldr_cons, step]
    by_cases hya : y = a
    · subst hya; exact mem_foldr_insertNew.mpr (Or.inl hx)
    · exact mem_foldr_insertNew.mpr (Or.inr (ih ((List.mem_cons.mp hy).resolve_left hya)))

/-- The accumulator of a fold with `step` is contained in the result. -/
theorem acc_subset_foldr_step (g : α → List α) (l acc : List α) :
    acc ⊆ List.foldr (step g) acc l := by
  induction l with
  | nil => exact fun _ h => h
  | cons a l ih =>
    rw [List.foldr_cons, step]
    exact fun x hx => acc_subset_foldr_insertNew (g a) _ (ih hx)

theorem foldr_step_nodup (g : α → List α) (l : List α) {acc : List α} (h : acc.Nodup) :
    (List.foldr (step g) acc l).Nodup := by
  induction l with
  | nil => exact h
  | cons a l ih => rw [List.foldr_cons, step]; exact foldr_insertNew_nodup _ ih

/-- The successor closure after `n` rounds: starting from `s`, each round
adds the successors of every reachable node. -/
def reach (next : α → List α) : Nat → List α → List α
  | 0, s => s
  | n + 1, s => List.foldr (step next) (reach next n s) (reach next n s)

/-- A list is closed under `next` if every successor of a member is a member. -/
def Closed (next : α → List α) (l : List α) : Prop :=
  ∀ y ∈ l, next y ⊆ l

variable (next : α → List α)

/-- Membership after one more round. -/
theorem mem_reach_succ (n : Nat) (s : List α) (x : α) :
    x ∈ reach next (n + 1) s ↔ x ∈ reach next n s ∨ ∃ y ∈ reach next n s, x ∈ next y := by
  rw [reach]
  constructor
  · exact mem_foldr_step_imp next _ _
  · rintro (h | ⟨y, hy, hx⟩)
    · exact acc_subset_foldr_step next _ _ h
    · exact mem_foldr_step_of next _ _ hy hx

theorem reach_subset_succ (n : Nat) (s : List α) : reach next n s ⊆ reach next (n + 1) s :=
  fun _ hx => (mem_reach_succ next n s _).mpr (Or.inl hx)

theorem reach_subset (n : Nat) {m : Nat} (h : n ≤ m) (s : List α) :
    reach next n s ⊆ reach next m s := by
  induction m with
  | zero => cases Nat.le_zero.mp h; exact fun _ hx => hx
  | succ m ih =>
    by_cases h' : n ≤ m
    · exact fun x hx => reach_subset_succ next m s (ih h' hx)
    · have : n = m + 1 := by omega
      subst this; exact fun _ hx => hx

theorem reach_nodup (n : Nat) {s : List α} (h : s.Nodup) : (reach next n s).Nodup := by
  induction n with
  | zero => exact h
  | succ n ih => rw [reach]; exact foldr_step_nodup _ _ ih

theorem reach_subset_nodes (nodes : List α) (n : Nat) {s : List α}
    (hs : s ⊆ nodes) (hn : ∀ x ∈ nodes, next x ⊆ nodes) : reach next n s ⊆ nodes := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    have key : ∀ (l : List α), l ⊆ nodes → List.foldr (step next) (reach next n s) l ⊆ nodes := by
      intro l hl
      induction l with
      | nil => exact ih
      | cons y ys hrec =>
        rw [List.foldr_cons, step]
        have h2 : List.foldr (step next) (reach next n s) ys ⊆ nodes :=
          hrec (fun z hz => hl (List.mem_cons_of_mem (y := y) hz))
        have hny : next y ⊆ nodes := hn y (hl (List.mem_cons_self))
        intro x hx
        rcases mem_foldr_insertNew.mp hx with h | h
        · exact hny h
        · exact h2 h
    rw [reach]
    exact key _ ih

/-- A round on a closed set adds nothing. -/
theorem closed_subset (l : List α) (h : Closed next l) {acc : List α} (hacc : acc ⊆ l) :
    List.foldr (step next) acc l ⊆ l := by
  have key : ∀ (l' : List α), l' ⊆ l → List.foldr (step next) acc l' ⊆ l := by
    intro l' hl'
    induction l' with
    | nil => exact hacc
    | cons y ys hrec =>
      rw [List.foldr_cons, step]
      have h2 := hrec (fun z hz => hl' (List.mem_cons_of_mem (y := y) hz))
      intro x hx
      rcases mem_foldr_insertNew.mp hx with hmem | hmem
      · exact h y (hl' (List.mem_cons_self)) hmem
      · exact h2 hmem
  exact key l (fun _ hx => hx)

/-- Closure propagates from one round to the next. -/
theorem closed_succ {n : Nat} {s : List α} (h : Closed next (reach next n s)) :
    Closed next (reach next (n + 1) s) := by
  have h1 : reach next (n + 1) s ⊆ reach next n s := by
    rw [reach]; exact closed_subset next _ h (fun x hx => hx)
  intro y hy z hz
  exact reach_subset_succ next n s (h y (h1 hy) hz)

theorem closed_stable {n : Nat} {s : List α} (h : Closed next (reach next n s)) (k : Nat) :
    Closed next (reach next (n + k) s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.add_succ]; exact closed_succ next ih

/-- An unclosed round grows the set strictly. -/
theorem length_lt_of_notClosed {n : Nat} {s : List α} (hns : (reach next n s).Nodup)
    (hnc : ¬ Closed next (reach next n s)) :
    (reach next n s).length + 1 ≤ (reach next (n + 1) s).length := by
  rcases Classical.not_forall.mp hnc with ⟨y, hy⟩
  have hy1 := (not_imp.mp hy).1
  have hnsub : ¬ next y ⊆ reach next n s := (not_imp.mp hy).2
  have hne : ¬ ∀ (a : α), a ∈ next y → a ∈ reach next n s := fun h => hnsub (fun a ha => h a ha)
  rcases Classical.not_forall.mp hne with ⟨x, hx⟩
  have hx1 := (not_imp.mp hx).1
  have hxr := (not_imp.mp hx).2
  have hx' : x ∈ reach next (n + 1) s := (mem_reach_succ next n s x).mpr (Or.inr ⟨y, hy1, hx1⟩)
  have hsub : insertNew x (reach next n s) ⊆ reach next (n + 1) s := by
    intro z hz
    rcases mem_insertNew.mp hz with rfl | h
    · exact hx'
    · exact reach_subset_succ next n s h
  have hlen := List.Nodup.length_le_of_subset (insertNew_nodup hns) hsub
  unfold insertNew at hlen
  rw [if_neg hxr, List.length_cons] at hlen
  exact hlen

/-- Each round either yields a closed set, or a strictly larger one. -/
theorem closed_or_grows (s : List α) (hns : s.Nodup) (n : Nat) :
    Closed next (reach next n s) ∨ s.length + n ≤ (reach next n s).length := by
  induction n with
  | zero => exact Or.inr (Nat.le_refl _)
  | succ n ih =>
    rcases ih with hc | hg
    · exact Or.inl (closed_succ next hc)
    · by_cases hc : Closed next (reach next n s)
      · exact Or.inl (closed_succ next hc)
      · right
        have := length_lt_of_notClosed next (reach_nodup next n hns) hc
        omega

/-- Under the bound, the closure is reached after `nodes.length` rounds. -/
theorem reach_stable (nodes : List α) (s : List α) (hs : s ⊆ nodes)
    (hn : ∀ x ∈ nodes, next x ⊆ nodes) (hns : s.Nodup) (k : Nat) :
    reach next (nodes.length + k) s ⊆ reach next nodes.length s := by
  have hnodes : ∀ n, reach next n s ⊆ nodes := fun n => reach_subset_nodes next nodes n hs hn
  have hlen : ∀ n, (reach next n s).length ≤ nodes.length := fun n =>
    List.Nodup.length_le_of_subset (reach_nodup next n hns) (hnodes n)
  have hclosed : Closed next (reach next nodes.length s) := by
    by_cases hnil : s = []
    · subst hnil
      have hc0 : Closed next (reach next 0 []) := by
        intro y hy; cases hy
      have hc := closed_stable next hc0 nodes.length
      rwa [Nat.zero_add] at hc
    · rcases closed_or_grows next s hns nodes.length with hc | hg
      · exact hc
      · have hle := hlen nodes.length
        cases s with
        | nil => exact absurd rfl hnil
        | cons a l =>
          rw [List.length_cons] at hg
          omega
  have key : ∀ k (x : α), x ∈ reach next (nodes.length + k) s → x ∈ reach next nodes.length s := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [Nat.add_succ, reach] at hx
      exact ih x (closed_subset next _ (closed_stable next hclosed k) (fun z hz => hz) hx)
  intro x hx
  exact key k x hx

/-- The inductive reachability relation: a member of the start set, or a
successor of a reachable node. -/
inductive Reachable (next : α → List α) (s : List α) : α → Prop where
  | start (x : α) : x ∈ s → Reachable next s x
  | step {y x : α} : Reachable next s y → x ∈ next y → Reachable next s x

/-- Every member of a round is reachable. -/
theorem reachable_of_mem_reach (n : Nat) (s : List α) {x : α} (h : x ∈ reach next n s) :
    Reachable next s x := by
  induction n generalizing x with
  | zero => exact Reachable.start x h
  | succ n ih =>
    rcases (mem_reach_succ next n s x).mp h with h | ⟨y, hy, hx⟩
    · exact ih h
    · exact Reachable.step (ih hy) hx

/-- Every reachable node is in the closure computed within the bound. -/
theorem mem_reach_of_reachable (nodes : List α) (s : List α) (hs : s ⊆ nodes)
    (hn : ∀ x ∈ nodes, next x ⊆ nodes) (hns : s.Nodup) {x : α} (h : Reachable next s x) :
    x ∈ reach next nodes.length s := by
  induction h with
  | start _ hx => exact reach_subset next 0 (Nat.zero_le _) s hx
  | @step y x hy hx ih =>
    have h1 : x ∈ reach next (nodes.length + 1) s :=
      (mem_reach_succ next nodes.length s x).mpr (Or.inr ⟨y, ih, hx⟩)
    exact reach_stable next nodes s hs hn hns 1 h1

/-- The closure computed within the bound is exactly the reachable set. -/
theorem mem_reach_iff (nodes : List α) (s : List α) (hs : s ⊆ nodes)
    (hn : ∀ x ∈ nodes, next x ⊆ nodes) (hns : s.Nodup) (x : α) :
    x ∈ reach next nodes.length s ↔ Reachable next s x :=
  ⟨reachable_of_mem_reach next nodes.length s, mem_reach_of_reachable next nodes s hs hn hns⟩

/-- The computed closure is closed under `next`. -/
theorem reach_closed (nodes : List α) (s : List α) (hs : s ⊆ nodes)
    (hn : ∀ x ∈ nodes, next x ⊆ nodes) (hns : s.Nodup) :
    Closed next (reach next nodes.length s) := fun y hy z hz =>
  (mem_reach_iff next nodes s hs hn hns z).mpr
    (Reachable.step ((mem_reach_iff next nodes s hs hn hns y).mp hy) hz)

/-- Any closed set containing the start set contains every reachable node. -/
theorem Reachable.mem_of_closed {s l : List α} (hsub : s ⊆ l) (hc : Closed next l) {x : α}
    (h : Reachable next s x) : x ∈ l := by
  induction h with
  | start _ hx => exact hsub hx
  | @step y x _ hx ih => exact hc y ih hx

/-- Any closed set containing the start set contains the computed closure. -/
theorem reach_subset_closed (nodes : List α) (s : List α) (hs : s ⊆ nodes)
    (hn : ∀ x ∈ nodes, next x ⊆ nodes) (hns : s.Nodup) {l : List α}
    (hsub : s ⊆ l) (hc : Closed next l) : reach next nodes.length s ⊆ l :=
  fun x hx => Reachable.mem_of_closed next hsub hc ((mem_reach_iff next nodes s hs hn hns x).mp hx)

#guard reach (fun n : Nat => [n + 1]) 3 [0] == [3, 2, 1, 0]
#guard (reach (fun n : Nat => if n = 0 then [1, 2] else []) 5 [0]).length == 3

end

end CppStd.Modules.Part01
