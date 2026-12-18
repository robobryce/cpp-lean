import CppStd.Strings.Part03.Basic

/-!
# [string.special] `swap`
-/

namespace CppStd.Strings.Part03

/-- Forms of exception specification used in the synopsis of [string.special]
([except.spec]). -/
inductive ExceptSpec where
  /-- No exception specification: the function may throw anything. -/
  | potentiallyThrowing
  /-- `noexcept`: never throws. -/
  | noexcept
  /-- `noexcept(E)`: throws nothing exactly when `E` is `noexcept`. -/
  | noexceptIf (innerNoexcept : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a function with this exception specification throws nothing. -/
def ExceptSpec.isNoexcept : ExceptSpec → Bool
  | .potentiallyThrowing => false
  | .noexcept => true
  | .noexceptIf c => c

/-- The allocator properties that the exception specification of the member
`basic_string::swap` depends on ([string.swap]/1:
`allocator_traits<Allocator>::propagate_on_container_swap::value ||
allocator_traits<Allocator>::is_always_equal::value`). -/
structure SwapAllocatorTraits where
  /-- `allocator_traits<Allocator>::propagate_on_container_swap::value` -/
  propagateOnContainerSwap : Bool
  /-- `allocator_traits<Allocator>::is_always_equal::value` -/
  isAlwaysEqual : Bool
  deriving Repr, DecidableEq, Inhabited

namespace BasicString

/-- Effects of the member `swap(basic_string& str)` ([string.swap]/2):
exchanges the contents of `*this` and `str`. Returns the post-states of
`*this` and `str`. -/
def memberSwap (a b : BasicString α) : BasicString α × BasicString α := (b, a)

theorem memberSwap_fst (a b : BasicString α) : (a.memberSwap b).1 = b := rfl

theorem memberSwap_snd (a b : BasicString α) : (a.memberSwap b).2 = a := rfl

/-- Exchanging twice restores the original contents. -/
theorem memberSwap_involutive (a b : BasicString α) :
    (a.memberSwap b).1.memberSwap (a.memberSwap b).2 = (a, b) := by
  simp only [memberSwap_fst, memberSwap_snd]
  rfl

/-- The exception specification of the member `swap` ([string.swap]/1). -/
def memberSwapNoexcept (t : SwapAllocatorTraits) : ExceptSpec :=
  .noexceptIf (t.propagateOnContainerSwap || t.isAlwaysEqual)

end BasicString

/-- The exception specification of the non-member `swap` of [string.special]:
`noexcept(noexcept(lhs.swap(rhs)))` — noexcept exactly when the member call
is. -/
def swapNoexcept (t : SwapAllocatorTraits) : ExceptSpec :=
  .noexceptIf (BasicString.memberSwapNoexcept t).isNoexcept

theorem swapNoexcept_isNoexcept (t : SwapAllocatorTraits) :
    (swapNoexcept t).isNoexcept = (t.propagateOnContainerSwap || t.isAlwaysEqual) := by
  simp [swapNoexcept, BasicString.memberSwapNoexcept, ExceptSpec.isNoexcept]

/-- The non-member `swap(lhs, rhs)` ([string.special]/1): "Equivalent to
`lhs.swap(rhs)`"; returns the post-states of `lhs` and `rhs`. -/
def swap (a b : BasicString α) : BasicString α × BasicString α := a.memberSwap b

theorem swap_eq_memberSwap (a b : BasicString α) : swap a b = a.memberSwap b := rfl

theorem swap_fst (a b : BasicString α) : (swap a b).1 = b := rfl

theorem swap_snd (a b : BasicString α) : (swap a b).2 = a := rfl

/-- `swap(a, b)` and `swap(b, a)` have the same effect. -/
theorem swap_symm (a b : BasicString α) : (swap a b).2 = (swap b a).1 := rfl

/-- Exchanging twice restores the original contents. -/
theorem swap_involutive (a b : BasicString α) : (swap a b).1.swap (swap a b).2 = (a, b) := by
  simp only [swap_fst, swap_snd]
  rfl

/-- Sizes are exchanged as well. -/
theorem swap_size (a b : BasicString α) : (swap a b).1.size = b.size ∧ (swap a b).2.size = a.size :=
  ⟨rfl, rfl⟩

/-- When the allocator traits make the member `noexcept`, the non-member
`swap` throws nothing; otherwise it may throw whatever the member throws. -/
theorem swap_throws_nothing_iff (t : SwapAllocatorTraits) :
    (swapNoexcept t).isNoexcept = true ↔
      t.propagateOnContainerSwap = true ∨ t.isAlwaysEqual = true := by
  rw [swapNoexcept_isNoexcept]
  cases t.propagateOnContainerSwap <;> cases t.isAlwaysEqual <;> simp

/-! ### Example -/

#guard swap ⟨"ab".toList⟩ ⟨"".toList⟩ = (⟨"".toList⟩, ⟨"ab".toList⟩)
#guard (swapNoexcept { propagateOnContainerSwap := false, isAlwaysEqual := true }).isNoexcept = true
#guard (swapNoexcept { propagateOnContainerSwap := false, isAlwaysEqual := false }).isNoexcept = false
#guard (swapNoexcept { propagateOnContainerSwap := true, isAlwaysEqual := false }) =
  .noexceptIf true

end CppStd.Strings.Part03
