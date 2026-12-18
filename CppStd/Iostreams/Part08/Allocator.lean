import CppStd.Core

/-!
# Allocator requirements — local model of [allocator.requirements.general]

Both [syncstream.osyncstream.overview]/1 and [fs.req]/5 require template
parameters named `Allocator` to meet the *Allocator* requirements. Those
requirements are owned by [allocator.requirements.general]; the minimal model
below captures what this unit needs: a value type, allocation and
deallocation, equality, default construction, and the `allocator_traits`
flags that [syncstream.syncbuf.assign] refers to.
-/

namespace CppStd.Iostreams.Part08

/-- Failure of `a.allocate(n)`: the storage could not be obtained
([allocator.requirements.general], `bad_alloc` is thrown). -/
inductive AllocError where
  /-- `std::bad_alloc` or the allocator's own exception. -/
  | outOfMemory
  deriving Repr, DecidableEq, Inhabited

/-- Address of an allocated block, as handed out by an allocator. -/
abbrev Block := Nat

/-- Minimal model of the *Allocator* requirements
([allocator.requirements.general]/2–3) for an allocator type `A` whose
`value_type` is `V`. -/
structure AllocatorRequirements (A V : Type) where
  /-- `a.allocate(n)`: storage for `n` objects of `V`, or failure. -/
  allocate : A → Nat → Except AllocError Block
  /-- `a.deallocate(p, n)`. -/
  deallocate : A → Block → Nat → Unit
  /-- Default construction (`Allocator()`): allocators are default
  constructible. -/
  unit : A
  /-- `a1 == a2`. -/
  eq : A → A → Bool
  /-- Equality is reflexive. -/
  eq_refl (a : A) : eq a a = true
  /-- Equality is symmetric. -/
  eq_symm {a b : A} : eq a b = true → eq b a = true
  /-- Equality is transitive. -/
  eq_trans {a b c : A} : eq a b = true → eq b c = true → eq a c = true
  /-- [allocator.requirements.general]/3: `a1 == a2` implies `a1` and `a2`
  can deallocate each other's storage; modelled as: equal allocators agree on
  the block handed out by `allocate`. -/
  eq_allocate {a₁ a₂ : A} (h : eq a₁ a₂ = true) (n : Nat) :
    (allocate a₁ n).map (fun b => (b, n)) = (allocate a₂ n).map (fun b => (b, n))

def AllocatorRequirements.unit' (R : AllocatorRequirements A V) : A := R.unit

namespace AllocatorRequirements

variable {A V : Type} (R : AllocatorRequirements A V)

/-- `a != b` as `!(a == b)` ([allocator.requirements.general]). -/
theorem ne_iff (a b : A) : (!R.eq a b || !R.eq b a) = true ↔ R.eq a b = false := by
  cases hb : R.eq a b with
  | true =>
    have hb' : R.eq b a = true := R.eq_symm hb
    exact ⟨fun h => absurd h (by simp [hb']), fun h => absurd h (by simp)⟩
  | false => exact ⟨fun _ => by simp, fun _ => by simp⟩

/-- `operator==` on allocators is an equivalence relation. -/
theorem eq_equivalence : Equivalence (fun a b => R.eq a b = true) where
  refl := R.eq_refl
  symm := fun h => R.eq_symm h
  trans := fun h₁ h₂ => R.eq_trans h₁ h₂

end AllocatorRequirements

/-- The `allocator_traits<Allocator>` properties this unit refers to. -/
structure AllocatorTraits (A : Type) where
  /-- `allocator_traits<Allocator>::propagate_on_container_move_assignment::value`
  ([syncstream.syncbuf.assign]/2). -/
  propagateOnContainerMoveAssignment : Bool
  /-- `allocator_traits<Allocator>::propagate_on_container_swap::value`
  ([syncstream.syncbuf.assign]/5). -/
  propagateOnContainerSwap : Bool
  deriving Repr, DecidableEq

end CppStd.Iostreams.Part08
