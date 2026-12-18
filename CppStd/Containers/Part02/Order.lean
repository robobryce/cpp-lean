import CppStd.Core

/-!
# Strict weak orders, key equivalence and partitioning

The comparison object `Compare` of an associative container induces a strict
weak ordering on `Key` ([associative.reqmts.general]/2). The definitions here
make that notion, the "equivalence of keys" it imposes
([associative.reqmts.general]/3) and the partitioning conditions on the
heterogeneous keys `kl`, `ku`, `ke`, `kx` ([associative.reqmts.general]/7)
precise, and prove the properties the draft assumes of them.
-/

namespace CppStd.Containers.Part02

/-- A strict weak order on `κ`: an irreflexive, transitive relation `comp`
for which incomparability is transitive ([alg.sorting]). -/
structure StrictWeakOrder (κ : Type) where
  /-- The comparison object: `comp a b` is `true` when `a` is ordered before
  `b`. -/
  comp : κ → κ → Bool
  /-- Irreflexivity. -/
  irrefl : ∀ a, comp a a = false
  /-- Transitivity. -/
  trans : ∀ a b c, comp a b = true → comp b c = true → comp a c = true
  /-- Incomparability is transitive. -/
  incomparable_trans : ∀ a b c, comp a b = false → comp b a = false →
    comp b c = false → comp c b = false → comp a c = false ∧ comp c a = false

namespace StrictWeakOrder

variable {κ : Type} (o : StrictWeakOrder κ)

/-- "Equivalent" under `o`: neither is ordered before the other. -/
def Equiv (a b : κ) : Prop := o.comp a b = false ∧ o.comp b a = false

/-- Boolean form of `Equiv`. -/
def equivb (a b : κ) : Bool := !o.comp a b && !o.comp b a

theorem equivb_iff {a b : κ} : o.equivb a b = true ↔ o.Equiv a b := by
  simp [equivb, Equiv]

/-- Asymmetry: a strict weak order is asymmetric. -/
theorem asym {a b : κ} (h : o.comp a b = true) : o.comp b a = false := by
  cases hb : o.comp b a with
  | false => rfl
  | true =>
    have := o.trans _ _ _ h hb
    simp [o.irrefl] at this

/-- Key lemma of strict weak orders: if `x` is before `y`, then every `z` is
either after `x` or before `y`. -/
theorem split {x y z : κ} (h : o.comp x y = true) :
    o.comp x z = true ∨ o.comp z y = true := by
  cases hxz : o.comp x z with
  | true => exact Or.inl rfl
  | false =>
    cases hzy : o.comp z y with
    | true => exact Or.inr rfl
    | false =>
      have hxz' : o.comp z x = false := by
        cases h1 : o.comp z x with
        | false => rfl
        | true =>
          have := o.trans _ _ _ h1 h
          rw [hzy] at this
          simp at this
      have hzy' : o.comp y z = false := by
        cases h1 : o.comp y z with
        | false => rfl
        | true =>
          have := o.trans _ _ _ h h1
          rw [hxz] at this
          simp at this
      have := o.incomparable_trans _ _ _ hxz hxz' hzy hzy'
      rw [h] at this
      simp at this

/-- Equivalence of keys is reflexive. -/
theorem Equiv.refl (a : κ) : o.Equiv a a := ⟨o.irrefl a, o.irrefl a⟩

/-- Equivalence of keys is symmetric. -/
theorem Equiv.symm {a b : κ} (h : o.Equiv a b) : o.Equiv b a := ⟨h.2, h.1⟩

/-- Equivalence of keys is transitive. -/
theorem Equiv.trans {a b c : κ} (h₁ : o.Equiv a b) (h₂ : o.Equiv b c) : o.Equiv a c := by
  refine ⟨?_, ?_⟩
  · cases hc : o.comp a c with
    | false => rfl
    | true =>
      rcases o.split (z := b) hc with h | h
      · exact absurd h (by simp [h₁.1])
      · exact absurd h (by simp [h₂.1])
  · cases hc : o.comp c a with
    | false => rfl
    | true =>
      rcases o.split (z := b) hc with h | h
      · exact absurd h (by simp [h₂.2])
      · exact absurd h (by simp [h₁.2])

/-- A key is never ordered before an equivalent key. -/
theorem Equiv.not_comp {a b : κ} (h : o.Equiv a b) : o.comp a b = false := h.1

/-- If `a` is before `b`, then `a` is before everything `b` is equivalent to. -/
theorem comp_of_equiv_right {a b c : κ} (h : o.comp a b = true) (e : o.Equiv b c) :
    o.comp a c = true := by
  rcases o.split (z := c) h with h' | h'
  · exact h'
  · exact absurd h' (by simp [e.2])

/-- If `a` is before `b`, then everything `a` is equivalent to is before `b`. -/
theorem comp_of_equiv_left {a b c : κ} (h : o.comp a b = true) (e : o.Equiv a c) :
    o.comp c b = true := by
  rcases o.split (z := c) h with h' | h'
  · exact absurd h' (by simp [e.1])
  · exact h'

/-- Nothing is both before and after another key. -/
theorem not_comp_and_comp {a b : κ} : o.comp a b = true → o.comp b a = false := o.asym

end StrictWeakOrder

/-! ### Partitioning with respect to a predicate ([alg.sorting]) -/

section Partition

variable {V : Type}

/-- `l` is partitioned with respect to `p`: every element satisfying `p`
precedes every element not satisfying it. -/
def IsPartitioned (p : V → Bool) (l : List V) : Prop :=
  ∀ (i j : Nat), i < j → ∀ vj, l[j]? = some vj → p vj = true → ∀ vi, l[i]? = some vi → p vi = true

end Partition

end CppStd.Containers.Part02
