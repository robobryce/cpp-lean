/-
Copyright (c) 2026 The C++ Standards Committee formalization contributors.
SPDX-License-Identifier: CC-BY-NC-SA-4.0

Formalization of [hive] (N4950 \S25.3.10): the header `<hive>` synopsis
[hive.syn], the class template `std::hive` [hive], its overview
[hive.overview], constructors and assignment [hive.cons], capacity
[hive.capacity], modifiers [hive.modifiers], operations [hive.operations] and
the free erasure functions [hive.erasure].

A `hive` is a sequence container with constant-time insertion and erasure
whose storage is managed in multiple element blocks. Insertion position is
chosen by the container and may reuse the memory locations of erased
elements; erased locations are skipped during iteration rather than causing
relocation ([hive.overview]/1, /3). Blocks holding elements are active, the
others reserved ([hive.overview]/2). Active block capacities follow an
implementation-defined growth factor ([hive.overview]/4) and are bounded by
minimum/maximum limits, set by the user or defaulted by the implementation,
which must lie within the implementation's hard limits ([hive.overview]/5).

The model: a `hive<T, Allocator>` is a `List T` of elements in iteration
order, the allocator, a list of element blocks (`Block`, with a capacity and
a number of occupied slots whose sum is the size) and the private
`current-limits`. Implementation-defined quantities (growth factor, default
and hard limits) are collected in `HiveImpl`. Members are `MemberSpec`s as in
`Deque.lean`.
-/
import CppStd.Containers.Part04.Common
import CppStd.Containers.Part04.Constructors

namespace CppStd.Containers.Part04

universe u v

/-! ## [hive.syn] Header `<hive>` synopsis -/

/-- `struct hive_limits { size_t min; size_t max; }`: the minimum and maximum
element capacities of the element blocks of a `hive`. -/
structure HiveLimits where
  /-- The minimum element capacity. -/
  min : Nat
  /-- The maximum element capacity. -/
  max : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `constexpr hive_limits(size_t minimum, size_t maximum) noexcept`. -/
def hiveLimits (minimum maximum : Nat) : HiveLimits := ⟨minimum, maximum⟩

/-- A pair of limits is *consistent* when the minimum is no larger than the
maximum ([hive.overview]/5, first bullet). -/
def HiveLimits.Consistent (lim : HiveLimits) : Prop := lim.min ≤ lim.max

/-- An element block is *within the bounds* of a pair of limits when its
capacity is greater-or-equal-to the minimum limit and less-than-or-equal-to
the maximum limit ([hive.overview]/5, last bullet). -/
def HiveLimits.withinBounds (lim : HiveLimits) (capacity : Nat) : Bool :=
  lim.min ≤ capacity && capacity ≤ lim.max

/-- The propositional form. -/
def HiveLimits.WithinBounds (lim : HiveLimits) (capacity : Nat) : Prop :=
  lim.withinBounds capacity = true

theorem HiveLimits.withinBounds_iff (lim : HiveLimits) (capacity : Nat) :
    lim.WithinBounds capacity ↔ lim.min ≤ capacity ∧ capacity ≤ lim.max := by
  simp only [HiveLimits.WithinBounds, HiveLimits.withinBounds, Bool.and_eq_true, decide_eq_true_eq]

/-- An element block: a contiguous region of memory holding up to `capacity`
elements, `used` of which are occupied. -/
structure Block where
  /-- The number of elements the block can hold. -/
  capacity : Nat
  /-- The number of elements currently held. -/
  used : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Well-formedness of a block: no more elements than capacity. -/
def Block.WF (b : Block) : Prop := b.used ≤ b.capacity

/-- An *active* block contains elements. -/
def Block.Active (b : Block) : Prop := 0 < b.used

/-- A *reserved* block contains no elements ([hive.overview]/2). -/
def Block.Reserved (b : Block) : Prop := b.used = 0

theorem Block.active_or_reserved (b : Block) : b.Active ∨ b.Reserved := by
  by_cases h : b.used = 0
  · exact Or.inr h
  · exact Or.inl (Nat.pos_of_ne_zero h)

/-- Implementation-defined parameters of a `hive`: the hard limits, the
default limits and the growth factor of active block capacities
([hive.overview]/4, /5). -/
structure HiveImpl (mx : Nat) where
  /-- The hard limits on element block capacities; the maximum hard limit
  shall be no larger than `max_size()`. -/
  hard : HiveLimits
  /-- The default limits used when none are specified by the user. -/
  default : HiveLimits
  /-- The growth factor: a new active block's capacity as a function of the
  summed capacities of the pre-existing active blocks. -/
  growth : Nat → Nat
  /-- The maximum hard limit is no larger than `max_size()`. -/
  hard_max_le : hard.max ≤ mx
  /-- The hard maximum is positive: a block can hold at least one element. -/
  hard_max_pos : 0 < hard.max
  /-- The hard minimum is no larger than the hard maximum. -/
  hard_consistent : hard.min ≤ hard.max
  /-- The default limits lie within the hard limits. -/
  default_within : hard.min ≤ default.min ∧ default.min ≤ default.max ∧ default.max ≤ hard.max

/-- `static constexpr bool hive::is_within_hard_limits(hive_limits lim)`: let
`hl` be `block_capacity_hard_limits()`; the result is
`hl.min <= lim.min && lim.min <= lim.max && lim.max <= hl.max`
([hive.capacity]/9). -/
def HiveImpl.isWithinHardLimits (impl : HiveImpl mx) (lim : HiveLimits) : Bool :=
  impl.hard.min ≤ lim.min && lim.min ≤ lim.max && lim.max ≤ impl.hard.max

theorem HiveImpl.isWithinHardLimits_eq (impl : HiveImpl mx) (lim : HiveLimits) :
    impl.isWithinHardLimits lim = true ↔
      impl.hard.min ≤ lim.min ∧ lim.min ≤ lim.max ∧ lim.max ≤ impl.hard.max := by
  simp only [HiveImpl.isWithinHardLimits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `static constexpr hive_limits block_capacity_hard_limits() noexcept`. -/
def HiveImpl.blockCapacityHardLimits (impl : HiveImpl mx) : HiveLimits := impl.hard

/-- `static constexpr hive_limits block_capacity_default_limits() noexcept`. -/
def HiveImpl.blockCapacityDefaultLimits (impl : HiveImpl mx) : HiveLimits := impl.default

/-- The default limits are within the hard limits. -/
theorem HiveImpl.default_within_hard (impl : HiveImpl mx) :
    impl.isWithinHardLimits impl.default = true := by
  rw [HiveImpl.isWithinHardLimits_eq]
  exact impl.default_within

/-! ## [hive.overview] Overview -/

/-- The state of a `hive<T, Allocator>`: the elements in iteration order, the
allocator, the element blocks and the private `current-limits`. -/
structure HiveState (α A : Type u) where
  /-- The elements, in iteration order. -/
  elems : List α
  /-- The allocator. -/
  alloc : A
  /-- The element blocks (active and reserved). -/
  blocks : List Block
  /-- The private `current-limits` data member. -/
  currentLimits : HiveLimits

/-- The size: the number of elements, which is the number of occupied slots. -/
def HiveState.size (s : HiveState α A) : Nat := s.elems.length

/-- The capacity of a list of blocks: the sum of their capacities. -/
def blocksCapacity (bs : List Block) : Nat := (bs.map Block.capacity).sum

/-- The total capacity: the number of elements that can be held without
allocating more element blocks ([hive.capacity]/1). -/
def HiveState.capacity (s : HiveState α A) : Nat := blocksCapacity s.blocks

/-- The occupied slots. -/
def HiveState.usedSlots (s : HiveState α A) : Nat := (s.blocks.map Block.used).sum

/-- Well-formedness: every block is well-formed, the number of occupied slots
is the size, and every block is within the hard limits. -/
def HiveState.WF (impl : HiveImpl mx) (s : HiveState α A) : Prop :=
  (∀ b ∈ s.blocks, Block.WF b) ∧ s.usedSlots = s.size ∧
    ∀ b ∈ s.blocks, impl.hard.min ≤ b.capacity ∧ b.capacity ≤ impl.hard.max

/-- `constexpr bool empty() const noexcept`. -/
def HiveState.empty (s : HiveState α A) : Bool := s.elems.isEmpty

/-- `constexpr size_type max_size() const noexcept`: the allocator's maximum. -/
def HiveState.maxSize (t : AllocatorTraits A) (_s : HiveState α A) : Nat := t.maxSize

/-- `constexpr hive_limits block_capacity_limits() const noexcept` returns
`current-limits` ([hive.capacity]/8). -/
def HiveState.blockCapacityLimits (s : HiveState α A) : HiveLimits := s.currentLimits

/-- The active blocks ([hive.overview]/2). -/
def HiveState.activeBlocks (s : HiveState α A) : List Block :=
  s.blocks.filter (fun b => 0 < b.used)

/-- The reserved blocks ([hive.overview]/2). -/
def HiveState.reservedBlocks (s : HiveState α A) : List Block :=
  s.blocks.filter (fun b => b.used == 0)

/-- The empty hive is well-formed. -/
theorem HiveState.wf_empty (impl : HiveImpl mx) (lim : HiveLimits) (a : A) :
    HiveState.WF impl (⟨[], a, [], lim⟩ : HiveState α A) :=
  ⟨(fun b hb => by simp at hb), rfl, (fun b hb => by simp at hb)⟩

/-- The overview requirements: a `hive` conforms to the container
requirements except for `operator==` and `operator!=`, meets the reversible and
allocator-aware container requirements and some sequence container
requirements; its iterators meet the `BidirectionalIterator` requirements and
model `three_way_comparable<strong_ordering>` ([hive.overview]/6, /7). -/
structure HiveMeetsContainerRequirements (H : Type u → Type u → Type u) (It : Type → Type v) where
  /-- `operator==` and `operator!=` are not provided. -/
  noEqualityOperators : Bool
  /-- Meets the reversible container requirements: `rbegin()`, `rend()`, ... -/
  reversible : Bool
  /-- Meets the allocator-aware container requirements. -/
  allocatorAware : Bool
  /-- Iterators are bidirectional. -/
  bidirectionalIterators : Bool
  /-- Iterators model `three_way_comparable<strong_ordering>`. -/
  threeWayComparable : Bool

/-- The `hive` overview facts, instantiated for the model. -/
def hiveOverview : HiveMeetsContainerRequirements (fun α _ => HiveState α A) (fun _ => Nat) :=
  { noEqualityOperators := true, reversible := true, allocatorAware := true,
    bidirectionalIterators := true, threeWayComparable := true }

/-- Erasures identify the memory locations of erased elements in constant
time by unspecified techniques and skip them during iteration instead of
relocating subsequent elements ([hive.overview]/3). In the model the erasure
of the element at index `p` removes exactly that element. -/
theorem hive_erase_no_relocation (p : Nat) (s : HiveState α A) (h : p < s.size) :
    (eraseAt p s.elems).length = s.size - 1 := eraseAt_length p s.elems h

/-! ## [hive.cons] Constructors, copy, and assignment -/

/-- The default constructor `constexpr hive() noexcept(noexcept(Allocator()))`
and `constexpr explicit hive(const Allocator&) noexcept`: an empty hive with
the implementation's default limits. Constant complexity ([hive.cons]/1). -/
def hiveCtorAlloc (impl : HiveImpl mx) : MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨[], a.alloc, [], impl.default⟩) (fun _ => True) .constant

/-- `constexpr hive(hive_limits block_limits, const Allocator&)`: an empty hive
whose `current-limits` is `block_limits`. Constant complexity
([hive.cons]/2). -/
def hiveCtorLimits (lim : HiveLimits) : MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨[], a.alloc, [], lim⟩) (fun _ => True) .constant

/-- `explicit hive(size_type n, const Allocator&)` and the overload with
`block_limits`: `n` default-inserted elements; linear in `n`. Requires `T`
to be `DefaultInsertable` ([hive.cons]/3). -/
def hiveCtorFillN (ops : ElemOps α) (lim : HiveLimits) :
    MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨ops.defaults a.count, a.alloc, [], lim⟩)
    (fun _ => True) (.linear CtorArgs.count)

/-- `hive(size_type n, const T& value, const Allocator&)` and the overload
with `block_limits`: `n` copies of `value`; linear in `n`. Requires `T` to be
`CopyInsertable` ([hive.cons]/4). -/
def hiveCtorCopiesN (ops : ElemOps α) (lim : HiveLimits) :
    MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨CtorArgs.requiredElems ops a, a.alloc, [], lim⟩)
    (fun _ => True) (.linear CtorArgs.count)

/-- `template<class InputIterator> hive(InputIterator first, InputIterator
last, const Allocator&)` and the overload with `block_limits`: the hive equals
the range `[first, last)`; linear in `distance(first, last)`
([hive.cons]/5). -/
def hiveCtorRange (lim : HiveLimits) : MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨a.sourceElems, a.alloc, [], lim⟩)
    (fun a => a.source.isRange) (.linear CtorArgs.count)

/-- `template<container-compatible-range<T> R> hive(from_range_t, R&& rg,
const Allocator&)` and the overload with `block_limits`: the elements of
`rg`; linear in `ranges::distance(rg)` ([hive.cons]/6). -/
def hiveCtorFromRange (lim : HiveLimits) : MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨a.sourceElems, a.alloc, [], lim⟩)
    (fun a => a.source.isFromRange) (.linear CtorArgs.count)

/-- If user-specified limits passed to a constructor or `reshape` are not
within the hard limits, or the minimum exceeds the maximum, the behavior is
erroneous and the effects are implementation-defined ([hive.overview]/5,
fourth bullet). This condition can be checked with `is_within_hard_limits`. -/
def HiveLimits.Erroneous (impl : HiveImpl mx) (lim : HiveLimits) : Prop :=
  impl.isWithinHardLimits lim = false

theorem HiveLimits.erroneous_iff (impl : HiveImpl mx) (lim : HiveLimits) :
    lim.Erroneous impl ↔ ¬ (impl.hard.min ≤ lim.min ∧ lim.min ≤ lim.max ∧ lim.max ≤ impl.hard.max) := by
  show impl.isWithinHardLimits lim = false ↔ _
  cases hb : impl.isWithinHardLimits lim with
  | true =>
    have hP := (HiveImpl.isWithinHardLimits_eq impl lim).1 hb
    simp only [Bool.true_eq_false, false_iff]
    exact fun hc => absurd hP hc
  | false =>
    simp only [true_iff]
    intro hP
    have h := (HiveImpl.isWithinHardLimits_eq impl lim).2 hP
    rw [hb] at h
    exact Bool.noConfusion h

/-- The behavior class of constructing with erroneous limits. -/
def hiveErroneousLimitsBehavior : BehaviorClass := .erroneous

/-- The effects of constructing with erroneous limits: implementation-defined. -/
def hiveErroneousLimitsEffect : ExceptionEffect := .unspecified

/-- `hive(initializer_list<T> il, const Allocator&)` and the overload with
`block_limits`: the elements of `il`; linear in `il.size()`. Requires `T` to
be `CopyInsertable` ([hive.cons]/9). -/
def hiveCtorInitList (lim : HiveLimits) (il : List α) :
    MemberSpec (CtorArgs α A Unit) (HiveState α A) Unit :=
  ctorSpec _ _ (fun a => ⟨il, a.alloc, [], lim⟩) (fun _ => True) (.linear fun _ => il.length)

/-- `hive(const hive& x)` and `hive(const hive& x, const type_identity_t<Allocator>&
alloc)`: a copy equal to `x`, with `current-limits` copied from `x`. Linear
in `x.size()`. Requires `T` to be `CopyInsertable` ([hive.cons]/7). -/
def hiveCopyCtor (ops : ElemOps α) (x : HiveState α A) (a : A) :
    MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ _ s' => s' = ⟨x.elems.map ops.copy, a, x.blocks, x.currentLimits⟩
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .copyConstructor)
    onException := none
    complexity := some (.map Prod.fst (.linear fun _ => x.size))
    invalidates := none }

/-- `hive(hive&& x) noexcept` and `hive(hive&& x, const type_identity_t<Allocator>&
alloc)`: the element blocks are moved from `x` (constant time) when the
allocators are equal, otherwise each element is moved (linear in `x.size()`)
and the iterators of `x` are invalidated. `x` is empty afterwards and the
relative order of the elements is preserved ([hive.cons]/8). -/
def hiveMoveCtor (ops : ElemOps α) (x : HiveState α A) (a : A) (sameAlloc : Bool) :
    MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ _ s' => s' = ⟨if sameAlloc then x.elems else x.elems.map ops.move, a,
        if sameAlloc then x.blocks else [], x.currentLimits⟩
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .moveConstructor)
    onException := none
    complexity := some (if sameAlloc then .constant else .map Prod.fst (.linear fun _ => x.size))
    invalidates := some fun _ => if sameAlloc then ⟨.none, .none, false⟩ else ⟨.all, .all, true⟩ }

/-- `hive& operator=(const hive& x)`: all elements are copy-assigned or
destroyed and the elements of `x` copied in order; `current-limits` is
unchanged. Linear in `size() + x.size()` ([hive.cons]/10). -/
def hiveCopyAssign (ops : ElemOps α) (x : HiveState α A) :
    MemberSpec PUnit (HiveState α A) (HiveState α A) :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = ⟨x.elems.map ops.copy, s.alloc, x.blocks, s.currentLimits⟩
    returns := fun _ _ s' r => r = s'
    throws := some (.onlyFrom .copyAssignment)
    onException := none
    complexity := some (.linear fun p => p.2.size + x.size)
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `hive& operator=(hive&& x) noexcept(...)`: the element blocks are moved
when the allocator propagates or compares equal, otherwise each element is
moved. `x` is empty afterwards. Linear in `size()` (and in `x.size()` when the
elements are moved) ([hive.cons]/11). -/
def hiveMoveAssign (ops : ElemOps α) (x : HiveState α A) (moveBlocks : Bool) :
    MemberSpec PUnit (HiveState α A) (HiveState α A) :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = ⟨if moveBlocks then x.elems else x.elems.map ops.move, s.alloc,
        if moveBlocks then x.blocks else [], if moveBlocks then x.currentLimits else s.currentLimits⟩
    returns := fun _ _ s' r => r = s'
    throws := some (.onlyFrom .moveAssignment)
    onException := none
    complexity := some (.linear fun p => p.2.size + if moveBlocks then 0 else x.size)
    invalidates := some fun _ => ⟨.all, .all, true⟩ }

/-- `template<class InputIterator> void assign(InputIterator first, InputIterator
last)`, `assign_range`, `assign(size_type n, const T& t)` and
`assign(initializer_list<T>)`: replace the contents. -/
def hiveAssign (xs : List α) : MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = xs ∧ s'.alloc = s.alloc ∧ s'.currentLimits = s.currentLimits
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.linear fun _ => xs.length)
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `allocator_type get_allocator() const noexcept`. -/
def hiveGetAllocator : MemberSpec PUnit (HiveState α A) A :=
  { pre := fun _ => True
    effect := fun _ _ _ => True
    returns := fun _ s _ r => r = s.alloc
    throws := none
    onException := none
    complexity := some .constant
    invalidates := none }

/-! ## Iterators -/

/-- `iterator` and `const_iterator` are modelled as element indices; `size`
denotes the past-the-end iterator. -/
abbrev HiveIterator := Nat

/-- `iterator begin() noexcept`, `end() noexcept`, `cbegin()`, `cend()`. -/
def HiveState.begin (_s : HiveState α A) : HiveIterator := 0

/-- `iterator end() noexcept`. -/
def HiveState.end' (s : HiveState α A) : HiveIterator := s.size

/-- `reverse_iterator rbegin()`, `rend()` ([container.rev.reqmts]): the
elements in reverse order, so `rbegin()` is the last element (or `rend()`
when empty) and `rend()` is `size`. -/
def HiveState.rbegin (s : HiveState α A) : HiveIterator := s.size - 1

/-- `reverse_iterator rend()`. -/
def HiveState.rend (s : HiveState α A) : HiveIterator := s.size

/-- `begin() == end()` exactly when the hive is empty. -/
theorem hive_begin_eq_end (s : HiveState α A) : s.begin = s.end' ↔ s.elems = [] := by
  simp only [HiveState.begin, HiveState.end', HiveState.size]
  cases s.elems with
  | nil => simp
  | cons x t => simp

/-! ## [hive.capacity] Capacity -/

/-- `constexpr size_type capacity() const noexcept`: the total number of
elements that `*this` can hold without requiring allocation of more element
blocks; constant complexity ([hive.capacity]/1). -/
def hiveCapacity : MemberSpec PUnit (HiveState α A) Nat :=
  { pre := fun _ => True
    effect := fun _ _ _ => True
    returns := fun _ s _ r => r = s.capacity
    throws := none
    onException := none
    complexity := some .constant
    invalidates := none }

/-- `void reserve(size_type n)`: if `n <= capacity()` there are no effects;
otherwise the capacity is increased by allocating reserved blocks. Ensures
`capacity() >= n`. Throws `length_error` if this would exceed `max_size()`.
All iterators and references remain valid ([hive.capacity]/2). -/
def hiveReserve (maxCap : Nat) (n : Nat) : MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => (n ≤ s.capacity → s' = s) ∧ s'.capacity ≥ max n s.capacity ∧
      s'.elems = s.elems ∧ s'.currentLimits = s.currentLimits
    returns := fun _ _ _ _ => True
    throws := some (.lengthErrorWhen fun _ => n > maxCap)
    onException := some fun _ => .noEffects
    complexity := some (.atMost fun p => if n ≤ p.2.capacity then 0 else n - p.2.capacity)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- Reserved blocks of total capacity `need`, each within the maximum limit
`mx` (so they can become active blocks): `need / mx` full blocks and, if
`need` is not a multiple of `mx`, one block holding the remainder. -/
def reservedBlocksFor (mx : Nat) (need : Nat) : List Block :=
  List.replicate (need / mx) ⟨mx, 0⟩ ++
    (if need % mx > 0 then [⟨need % mx, 0⟩] else [])

theorem reservedBlocksFor_capacity (mx : Nat) (need : Nat) :
    blocksCapacity (reservedBlocksFor mx need) = need := by
  have hs : (List.map Block.capacity (List.replicate (need / mx) ⟨mx, 0⟩)).sum = need / mx * mx := by
    rw [List.map_replicate, List.sum_replicate_nat]
  have h1 : (List.map Block.capacity [(⟨need % mx, 0⟩ : Block)]).sum = need % mx := rfl
  have hdm := Nat.div_add_mod need mx
  simp only [reservedBlocksFor, blocksCapacity, List.map_append, List.sum_append_nat]
  split
  · rw [hs, h1, Nat.mul_comm]
    exact hdm
  · next h =>
    have h0 : need % mx = 0 := by omega
    rw [h0] at hdm
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, hs]
    rw [Nat.mul_comm]
    exact hdm

theorem reservedBlocksFor_within (mx : Nat) (hmx : 0 < mx) (need : Nat) :
    ∀ b ∈ reservedBlocksFor mx need, b.capacity ≤ mx := by
  intro b hb
  simp only [reservedBlocksFor, List.mem_append, List.mem_replicate] at hb
  rcases hb with ⟨_, hb⟩ | hb
  · subst hb; exact Nat.le_refl _
  · split at hb
    · rw [List.mem_singleton.mp hb]
      show need % mx ≤ mx
      exact Nat.le_of_lt (Nat.mod_lt need hmx)
    · cases hb

/-- `void shrink_to_fit()`: a non-binding request to reduce `capacity()` to be
closer to `size()`; never increases the capacity; no effects if `capacity() ==
size()` ([hive.capacity]/3). -/
def HiveState.ShrinkEffect (s s' : HiveState α A) : Prop :=
  s'.capacity ≤ s.capacity ∧ s'.elems.Perm s.elems ∧ (s.capacity = s.size → s' = s)

/-- `void trim_capacity() noexcept`: all reserved blocks are deallocated;
`void trim_capacity(size_type n) noexcept`: if `n >= capacity()` there are no
effects, otherwise the capacity is reduced to no less than `n`. All iterators
and references remain valid ([hive.capacity]/4). The budget is the amount of
capacity that may still be removed; a reserved block of positive capacity is
removed when it fits in the budget. -/
def trimGo : Nat → List Block → List Block
  | _, [] => []
  | budget, b :: bs =>
    if b.used = 0 ∧ 0 < b.capacity ∧ b.capacity ≤ budget then trimGo (budget - b.capacity) bs
    else b :: trimGo budget bs

theorem trimGo_capacity_le (budget : Nat) (bs : List Block) :
    blocksCapacity (trimGo budget bs) + budget ≥ blocksCapacity bs := by
  induction bs generalizing budget with
  | nil => simp [blocksCapacity]
  | cons b bs ih =>
    simp only [trimGo, blocksCapacity, List.map_cons, List.sum_cons]
    split
    · next _ =>
      have := ih (budget - b.capacity)
      simp only [blocksCapacity] at this
      omega
    · next _ =>
      have := ih budget
      simp only [blocksCapacity] at this
      simp only [List.map_cons, List.sum_cons]
      omega

theorem trimGo_capacity_ge (budget : Nat) (bs : List Block) :
    blocksCapacity (trimGo budget bs) ≤ blocksCapacity bs := by
  induction bs generalizing budget with
  | nil => simp [trimGo, blocksCapacity]
  | cons b bs ih =>
    simp only [trimGo, blocksCapacity, List.map_cons, List.sum_cons]
    split
    · next _ =>
      have := ih (budget - b.capacity)
      simp only [blocksCapacity] at this
      omega
    · next _ =>
      have := ih budget
      simp only [blocksCapacity] at this
      simp only [List.map_cons, List.sum_cons]
      omega

/-- `trimGo` keeps every active block. -/
theorem trimGo_keeps_active (budget : Nat) (bs : List Block) (b : Block) (hb : b ∈ bs)
    (hba : b.Active) : b ∈ trimGo budget bs := by
  induction bs generalizing budget with
  | nil => cases hb
  | cons a t ih =>
    simp only [trimGo]
    split
    · next h =>
      have hm : b ∈ t := by
        rcases List.mem_cons.mp hb with h1 | h2
        · exact absurd (h1 ▸ hba) (by intro hc; simp only [Block.Active, h.1] at hc; omega)
        · exact h2
      exact ih (budget - a.capacity) hm
    · next _ =>
      have hm : b ∈ t ∨ b = a := by
        rcases List.mem_cons.mp hb with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
      rcases hm with h1 | h1
      · exact List.mem_cons_of_mem _ (ih budget h1)
      · exact h1 ▸ List.mem_cons_self

/-- With a budget equal to the total capacity, every surviving block is
active (a reserved block of positive capacity fits in the budget). -/
theorem trimGo_all_reserved_removed (budget : Nat) (bs : List Block)
    (h : blocksCapacity bs ≤ budget) :
    ∀ b ∈ trimGo budget bs, b.used ≠ 0 ∨ b.capacity = 0 := by
  induction bs generalizing budget with
  | nil => simp [trimGo]
  | cons b bs ih =>
    have hsplit : blocksCapacity (b :: bs) = b.capacity + blocksCapacity bs := rfl
    simp only [trimGo]
    by_cases hb : b.used = 0 ∧ 0 < b.capacity ∧ b.capacity ≤ budget
    · rw [ite_eq_left hb]
      intro b' hb'
      exact ih (budget - b.capacity) (by omega) b' hb'
    · rw [ite_eq_right hb]
      intro b' hb'
      rcases List.mem_cons.mp hb' with h1 | h2
      · cases h1
        by_cases h0 : b.used = 0
        · have hpos : 0 < b.capacity ∨ b.capacity = 0 := by omega
          rcases hpos with hpos | hpos
          · exact absurd ⟨h0, hpos, by omega⟩ hb
          · exact Or.inr hpos
        · exact Or.inl h0
      · exact ih budget (by omega) b' h2

/-- `trim_capacity(n)`. -/
def HiveState.trimCapacity (n : Nat) (s : HiveState α A) : HiveState α A :=
  { s with blocks := trimGo (s.capacity - n) s.blocks }

/-- The capacity after `trim_capacity(n)`: no less than `n` and no more than
before. -/
theorem hiveTrimCapacity_capacity (n : Nat) (s : HiveState α A) :
    (s.trimCapacity n).capacity ≥ min n s.capacity ∧ (s.trimCapacity n).capacity ≤ s.capacity := by
  have h1 := trimGo_capacity_le (s.capacity - n) s.blocks
  have h2 := trimGo_capacity_ge (s.capacity - n) s.blocks
  have hc : (s.trimCapacity n).capacity = blocksCapacity (trimGo (s.capacity - n) s.blocks) := rfl
  rw [hc]
  simp only [HiveState.capacity] at h1 h2 ⊢
  omega

/-- `trim_capacity(n)` keeps all active blocks, so all iterators and
references to elements remain valid ([hive.capacity]/4). -/
theorem hiveTrimCapacity_keeps_active (n : Nat) (s : HiveState α A) (b : Block)
    (hb : b ∈ s.blocks) (hba : b.Active) : b ∈ (s.trimCapacity n).blocks :=
  trimGo_keeps_active _ _ _ hb hba

/-- `trim_capacity()` removes every reserved block of positive capacity. -/
theorem hiveTrimCapacity_all (s : HiveState α A) :
    ∀ b ∈ (s.trimCapacity 0).blocks, b.Active ∨ b.capacity = 0 := by
  intro b hb
  rw [HiveState.trimCapacity] at hb
  have := trimGo_all_reserved_removed (blocksCapacity s.blocks - 0) s.blocks (by omega) b hb
  rcases this with h | h
  · exact Or.inl (Nat.pos_of_ne_zero h)
  · exact Or.inr h

/-- With a zero budget no block is removed. -/
theorem trimGo_zero (bs : List Block) : trimGo 0 bs = bs := by
  induction bs with
  | nil => rfl
  | cons a t ih =>
    rw [trimGo, ite_eq_right (fun hc => absurd hc.2.2 (Nat.not_le.2 hc.2.1)), ih]

/-- If `n >= capacity()`, `trim_capacity(n)` has no effects. -/
theorem hiveTrimCapacity_noEffects (n : Nat) (s : HiveState α A) (h : s.capacity ≤ n) :
    s.trimCapacity n = s := by
  simp only [HiveState.trimCapacity]
  have hb : s.capacity - n = 0 := by omega
  rw [hb, trimGo_zero]

/-- Active blocks holding exactly `n` elements, each within the bounds of
`lim`: `n / lim.max` full blocks and one block holding the remainder (with
capacity at least `lim.min`). -/
def activeBlocksFor (lim : HiveLimits) (n : Nat) : List Block :=
  List.replicate (n / lim.max) ⟨lim.max, lim.max⟩ ++
    (if n % lim.max > 0 then [⟨max (n % lim.max) lim.min, n % lim.max⟩] else [])

/-- The blocks produced by `activeBlocksFor` hold exactly `n` elements, are
well-formed and within the bounds of `lim`. -/
theorem activeBlocksFor_spec (lim : HiveLimits) (hmax : 0 < lim.max) (hmin : lim.min ≤ lim.max)
    (n : Nat) :
    (∀ b ∈ activeBlocksFor lim n, lim.WithinBounds b.capacity ∧ Block.WF b) ∧
      ((activeBlocksFor lim n).map Block.used).sum = n := by
  constructor
  · intro b hb
    simp only [activeBlocksFor, List.mem_append, List.mem_replicate] at hb
    rcases hb with ⟨_, hb⟩ | hb
    · subst hb
      simp only [HiveLimits.WithinBounds, HiveLimits.withinBounds, Block.WF, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨hmin, Nat.le_refl _⟩, Nat.le_refl _⟩
    · split at hb
      · rw [List.mem_singleton.mp hb]
        have hlt : n % lim.max < lim.max := Nat.mod_lt n hmax
        simp only [HiveLimits.WithinBounds, HiveLimits.withinBounds, Block.WF, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · cases hb
  · have hs : (List.map Block.used (List.replicate (n / lim.max) ⟨lim.max, lim.max⟩)).sum =
        n / lim.max * lim.max := by
      rw [List.map_replicate, List.sum_replicate_nat]
    have h1 : (List.map Block.used [(⟨max (n % lim.max) lim.min, n % lim.max⟩ : Block)]).sum =
        n % lim.max := rfl
    have hdm := Nat.div_add_mod n lim.max
    simp only [activeBlocksFor, List.map_append, List.sum_append_nat]
    split
    · rw [hs, h1, Nat.mul_comm]
      exact hdm
    · next hr =>
      have h0 : n % lim.max = 0 := by omega
      rw [h0] at hdm
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, hs]
      rw [Nat.mul_comm]
      exact hdm

/-- `void reshape(hive_limits block_limits)`: the elements of active blocks not
within the bounds of `block_limits` are reallocated to blocks within the
bounds, the other blocks are deallocated and `current-limits` is assigned
`block_limits`. `size()` is unchanged ([hive.capacity]/10). -/
def HiveState.reshape (lim : HiveLimits) (s : HiveState α A) : HiveState α A :=
  let kept : List Block := s.blocks.filter (fun b => lim.withinBounds b.capacity)
  let displaced : Nat := ((s.blocks.filter (fun b => !(lim.withinBounds b.capacity))).map Block.used).sum
  { s with blocks := kept ++ activeBlocksFor lim displaced, currentLimits := lim }

theorem hiveReshape_size (lim : HiveLimits) (s : HiveState α A) : (s.reshape lim).size = s.size := rfl

/-- `reshape` assigns `block_limits` to `current-limits`. -/
theorem hiveReshape_limits (lim : HiveLimits) (s : HiveState α A) :
    (s.reshape lim).currentLimits = lim := rfl

/-- After `reshape`, every block is within the bounds of the new limits (given
consistent limits with a positive maximum). -/
theorem hiveReshape_within (lim : HiveLimits) (hmax : 0 < lim.max) (hmin : lim.min ≤ lim.max)
    (s : HiveState α A) : ∀ b ∈ (s.reshape lim).blocks, lim.WithinBounds b.capacity := by
  intro b hb
  simp only [HiveState.reshape, List.mem_append, List.mem_filter] at hb
  rcases hb with ⟨_, hb⟩ | hb
  · exact hb
  · exact (activeBlocksFor_spec lim hmax hmin _).1 b hb |>.1

/-! ## [hive.modifiers] Modifiers -/

/-- The insertion position chosen by the container: implementation-defined;
the model appends at the end of the sequence. -/
def hiveInsertPos (s : HiveState α A) : Nat := s.size

/-- Insertion of one element: constant time, exactly one object of `T`
constructed, the past-the-end iterator is invalidated, no effects if an
exception is thrown ([hive.modifiers]/1). -/
def hiveInsert (x : α) (s : HiveState α A) : HiveIterator × HiveState α A :=
  (hiveInsertPos s, { s with elems := insertAt (hiveInsertPos s) x s.elems })

theorem hiveInsert_length (x : α) (s : HiveState α A) :
    (hiveInsert x s).2.size = s.size + 1 := by
  simp only [hiveInsert, hiveInsertPos, HiveState.size]
  rw [insertAt_length _ _ _ (Nat.le_refl _)]

theorem hiveInsert_returns (x : α) (s : HiveState α A) : (hiveInsert x s).1 = s.size := rfl

/-- `template<class... Args> iterator emplace(Args&&... args)`,
`emplace_hint(hint, args...)` (the hint is ignored), `insert(const T& x)`,
`insert(hint, x)`, `insert(T&& x)`, `insert(hint, T&& x)`: equivalent to
`emplace`. -/
def hiveEmplace (x : α) : MemberSpec PUnit (HiveState α A) HiveIterator :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = (hiveInsert x s).2
    returns := fun _ s _ r => r = hiveInsertPos s
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both .constant (.exactly fun _ => 1))
    invalidates := some fun _ => ⟨.none, .none, true⟩ }

/-- `void insert(initializer_list<T> rg)`, `insert_range`, and
`insert(first, last)`: inserts copies of the elements of `rg`; each iterator
in `rg` is dereferenced exactly once; linear in the number inserted with
exactly one object constructed per element ([hive.modifiers]/3). -/
def hiveInsertRange (xs : List α) : MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = { s with elems := s.elems ++ xs }
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both (.linear fun _ => xs.length) (.exactly fun _ => xs.length))
    invalidates := some fun _ => ⟨.none, .none, xs.length > 0⟩ }

/-- `void insert(size_type n, const T& x)`: `n` copies of `x`; linear in `n`
([hive.modifiers]/4). -/
def hiveInsertN (ops : ElemOps α) (n : Nat) (x : α) : MemberSpec PUnit (HiveState α A) Unit :=
  hiveInsertRange (ops.copies n x)

/-- Invalidation caused by erasing the element at `position`: references,
pointers and iterators to the erased element, plus the past-the-end iterator
if the last element is erased ([hive.modifiers]/6). -/
def hiveEraseInvalidation (position : Nat) (s : HiveState α A) : Validity :=
  ⟨.erasedOnly, .erasedOnly, position + 1 = s.size⟩

/-- `iterator erase(const_iterator position)`: linear in the number of
elements erased. -/
def hiveErase (pos : Nat) : MemberSpec PUnit (HiveState α A) HiveIterator :=
  { pre := fun _ => True
    effect := fun _ s s' => pos < s.size → s'.elems = eraseAt pos s.elems
    returns := fun _ s _ r => pos < s.size → r = min (pos + 1) (eraseAt pos s.elems).length
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.exactly fun _ => 1)
    invalidates := some fun p => hiveEraseInvalidation pos p.2 }

/-- `iterator erase(const_iterator first, const_iterator last)`: erases the
elements in `[first, last)` and returns `last`. Linear in the number erased,
plus at worst linear in the number of element blocks if any active block
becomes empty. -/
def hiveEraseRange (f l : Nat) : MemberSpec PUnit (HiveState α A) HiveIterator :=
  { pre := fun _ => True
    effect := fun _ s s' => f ≤ l → l ≤ s.size → s'.elems = eraseRange f l s.elems
    returns := fun _ s _ r => f ≤ l → l ≤ s.size → r = l
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.atMost fun p => l - f + p.2.blocks.length)
    invalidates := some fun p => ⟨.erasedOnly, .erasedOnly, p.2.size ≤ l⟩ }

theorem hiveErase_length (p : Nat) (s : HiveState α A) (h : p < s.size) :
    (eraseAt p s.elems).length = s.size - 1 := eraseAt_length p s.elems h

theorem hiveEraseRange_length (f l : Nat) (s : HiveState α A) (h1 : f ≤ l) (h2 : l ≤ s.size) :
    (eraseRange f l s.elems).length = s.size - (l - f) := by
  rw [eraseRange_length f l s.elems h1 h2]
  simp only [HiveState.size]

/-- `void swap(hive& x) noexcept(...)`: exchanges the contents, `capacity()`
and `current-limits` of `*this` and `x`. Constant complexity
([hive.modifiers]/7). -/
def hiveSwap : MemberSpec (HiveState α A) (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun x _ s' => s' = x
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some .constant
    invalidates := none }

/-- `void clear() noexcept`: erases all elements. -/
def hiveClear : MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = [] ∧ s'.currentLimits = s.currentLimits
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both (.linear fun p => p.2.size) (.exactly fun p => p.2.size))
    invalidates := some fun _ => ⟨.all, .all, true⟩ }

/-! ## [hive.operations] Operations -/

/-- `void splice(hive& x)` / `splice(hive&& x)`: inserts the contents of `x`
into `*this` and `x` becomes empty; the active blocks of `x` are transferred,
its reserved blocks are not ([hive.operations]/2). -/
def hiveSplice (s x : HiveState α A) : HiveState α A × HiveState α A :=
  ({ s with elems := s.elems ++ x.elems, blocks := s.blocks ++ x.activeBlocks },
   { x with elems := [], blocks := x.reservedBlocks })

theorem hiveSplice_length (s x : HiveState α A) :
    (hiveSplice s x).1.size = s.size + x.size := by
  simp only [hiveSplice, HiveState.size, List.length_append]

theorem hiveSplice_other_empty (s x : HiveState α A) : (hiveSplice s x).2.elems = [] := rfl

/-- The reserved blocks of `x` are not transferred. -/
theorem hiveSplice_reserved_stay (s x : HiveState α A) :
    (hiveSplice s x).2.blocks = x.reservedBlocks := rfl

/-- The splice spec: requires equal allocators and `addressof(x) != this`;
throws `length_error` if any of `x`'s active blocks is not within the bounds
of `current-limits`; linear in the total number of element blocks of both;
invalidates the past-the-end iterators of both. -/
def hiveSpliceSpec (lim : HiveLimits) : MemberSpec (HiveState α A) (HiveState α A) Unit :=
  { pre := fun x => ∀ b ∈ x.activeBlocks, lim.WithinBounds b.capacity
    effect := fun x s s' => s' = (hiveSplice s x).1
    returns := fun _ _ _ _ => True
    throws := some (.lengthErrorWhen fun x => ∃ b ∈ x.activeBlocks, !(lim.withinBounds b.capacity))
    onException := some fun _ => .noEffects
    complexity := some (.linear fun p => p.1.blocks.length + p.2.blocks.length)
    invalidates := some fun _ => ⟨.none, .none, true⟩ }

/-- Splicing a hive into itself is erroneous and has no effects
([hive.operations]/2). -/
def hiveSpliceSelfBehavior : BehaviorClass := .erroneous

/-- `template<class BinaryPredicate = equal_to<T>> size_type unique(BinaryPredicate
binary_pred)`: erases all but the first element of every consecutive group of
equivalent elements; returns the number erased; exactly `size() - 1`
applications of the predicate when non-empty ([hive.operations]/3). -/
def hiveUnique (eq : α → α → Bool) : MemberSpec PUnit (HiveState α A) Nat :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = { s with elems := uniqueAdj eq s.elems }
    returns := fun _ s _ r => r = s.size - (uniqueAdj eq s.elems).length
    throws := some (.onlyFrom .predicate)
    onException := none
    complexity := some (.exactly fun p => p.2.size - if p.2.empty then 0 else 1)
    invalidates := some fun _ => ⟨.erasedOnly, .erasedOnly, true⟩ }

/-- The predicate is applied exactly `size() - 1` times when non-empty. -/
theorem hiveUnique_count (eq : α → α → Bool) (l : List α) :
    uniqueAdjCount eq l = l.length - if l.isEmpty then 0 else 1 := by
  cases l with
  | nil => rfl
  | cons x t =>
    rw [uniqueAdjCount_eq eq (x :: t) (by simp)]
    simp

/-- `template<class Compare = less<T>> void sort(Compare comp)`: sorts
`*this` according to `comp`; `O(N log N)` comparisons; may allocate and
invalidate iterators; not required to be stable; if an exception is thrown the
order is unspecified ([hive.operations]/4). -/
def hiveSort (le : α → α → Bool) : MemberSpec PUnit (HiveState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = sortStable le s.elems
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .comparison)
    onException := some fun _ => .unspecified
    complexity := some (.approximatelyNLogN fun p => p.2.size)
    invalidates := some fun _ => ⟨.all, .all, true⟩ }

/-- The sorted hive is a permutation of the original. -/
theorem hiveSort_perm (le : α → α → Bool) (s : HiveState α A) :
    (sortStable le s.elems).Perm s.elems := sortStable_perm le s.elems

/-- `iterator get_iterator(const_pointer p) noexcept`: `p` points to an
element of `*this`; the result points to the same element. Linear in the
number of active blocks ([hive.operations]/5). -/
def hiveGetIterator (p : Nat) : MemberSpec PUnit (HiveState α A) HiveIterator :=
  { pre := fun _ => True
    effect := fun _ _ _ => True
    returns := fun _ s _ r => p < s.size → r = p
    throws := none
    onException := none
    complexity := some (.linear fun p => (p.2.activeBlocks).length)
    invalidates := none }

/-! ## [hive.erasure] Erasure -/

/-- `template<class T, class Allocator, class U = T> size_type erase(hive<T,
Allocator>& c, const U& value)`: equivalent to
`erase_if(c, [&](const auto& elem) { return elem == value; })`
([hive.erasure]/1). -/
def hiveEraseValue [BEq α] (value : α) (s : HiveState α A) : Nat × HiveState α A :=
  let r := eraseIfLoop (fun a => a == value) 0 s.elems
  (s.size - r.length, { s with elems := r })

/-- `template<class T, class Allocator, class Predicate> size_type
erase_if(hive<T, Allocator>& c, Predicate pred)`: equivalent to the loop
`for (auto i = c.begin(); i != c.end(); ) { if (pred(*i)) i = c.erase(i); else
++i; } return original_size - c.size();` ([hive.erasure]/2). -/
def hiveEraseIf (p : α → Bool) (s : HiveState α A) : Nat × HiveState α A :=
  let r := eraseIfLoop p 0 s.elems
  (s.size - r.length, { s with elems := r })

/-- The loop erases exactly the elements satisfying `pred`. -/
theorem hiveEraseIf_eq_removeIf (p : α → Bool) (s : HiveState α A) :
    (hiveEraseIf p s).2.elems = removeIf p s.elems := eraseIfLoop_zero p s.elems

/-- The count returned is the number of elements satisfying `pred`. -/
theorem hiveEraseIf_count (p : α → Bool) (s : HiveState α A) :
    (hiveEraseIf p s).1 = s.elems.countP p := by
  simp only [hiveEraseIf, HiveState.size]
  exact eraseIfLoop_count p s.elems

/-- `erase(c, value)` is `erase_if` with the equality predicate. -/
theorem hiveEraseValue_eq_eraseIf [BEq α] (value : α) (s : HiveState α A) :
    hiveEraseValue value s = hiveEraseIf (fun a => a == value) s := rfl

#guard (hiveEraseIf (fun x => x % 2 == 1) (⟨[1, 2, 3], (), [], hiveLimits 1 4⟩ : HiveState Nat Unit)).1 = 2
#guard (hiveSplice (⟨[1], (), [], hiveLimits 1 4⟩ : HiveState Nat Unit) ⟨[2], (), [], hiveLimits 1 4⟩).1.elems = [1, 2]
#guard blocksCapacity (reservedBlocksFor 4 10) = 10
#guard ((⟨[], (), [], hiveLimits 1 4⟩ : HiveState Nat Unit).trimCapacity 0).capacity = 0

end CppStd.Containers.Part04
