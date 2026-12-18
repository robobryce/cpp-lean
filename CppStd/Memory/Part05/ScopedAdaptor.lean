import CppStd.Memory.Part05.Basic

/-!
# [allocator.adaptor]: class template `scoped_allocator_adaptor`

An adaptor `scoped_allocator_adaptor<OuterAlloc, InnerAllocs...>` is modelled
as a node: the outer allocator (from which the adaptor is derived) and,
unless there are no inner allocators, the node denoting
`scoped_allocator_adaptor<InnerAllocs...>`. The outer allocator may itself be
an adaptor, which is what makes `OUTERMOST` a recursive operation.
-/

namespace CppStd.Memory.Part05

/-- The part of `allocator_traits<A>` ([allocator.traits]) that
[allocator.adaptor.types] and [allocator.adaptor.members] depend on; the
remaining members are abstract functions over the world `W`. -/
structure AllocatorTraits (W : Type) where
  /-- Identity used for `a == b` ([scoped.adaptor.operators]). -/
  id : Nat
  /-- `allocator_traits<A>::propagate_on_container_copy_assignment::value`. -/
  propagateCopy : Bool
  /-- `allocator_traits<A>::propagate_on_container_move_assignment::value`. -/
  propagateMove : Bool
  /-- `allocator_traits<A>::propagate_on_container_swap::value`. -/
  propagateSwap : Bool
  /-- `allocator_traits<A>::is_always_equal::value`. -/
  isAlwaysEqual : Bool
  /-- `allocator_traits<A>::allocate(a, n)` returns storage for `n` objects. -/
  allocate : Nat → W → Except Exception (Block × W)
  /-- `allocator_traits<A>::deallocate(a, p, n)`. -/
  deallocate : Nat → Nat → W → W
  /-- `allocator_traits<A>::max_size(a)`. -/
  maxSize : Nat
  /-- `allocator_traits<A>::construct(a, p, args...)`; the first argument
  identifies (`id`) the allocator to be used in uses-allocator construction
  ([allocator.uses.construction]); a plain allocator ignores it, an adaptor
  passes its inner allocator so that
  `OUTERMOST_ALLOC_TRAITS(*this)::construct` receives the arguments produced
  by `uses_allocator_construction_args`. -/
  construct : Nat → Nat → List Nat → W → Throws W
  /-- `allocator_traits<A>::destroy(a, p)`. -/
  destroy : Nat → W → W
  /-- `allocator_traits<A>::select_on_container_copy_construction(a)`:
  `some a'` when the result is a distinct allocator `a'`, `none` when it is
  a copy of `a` itself. -/
  selectOnCopy : Option (AllocatorTraits W)

instance : Inhabited (AllocatorTraits W) :=
  ⟨⟨0, false, false, false, false, fun _ _ => Except.error .badAlloc, fun _ _ w => w, 0,
    fun _ _ _ _w => Except.error (Exception.arbitrary 0), fun _ w => w, none⟩⟩

/-- Equality of two allocators `a == b`. -/
def AllocatorTraits.eq (a b : AllocatorTraits W) : Bool := a.id == b.id

theorem AllocatorTraits.eq_refl (a : AllocatorTraits W) : AllocatorTraits.eq a a = true := by
  simp [AllocatorTraits.eq]

theorem AllocatorTraits.eq_symm (a b : AllocatorTraits W) :
    AllocatorTraits.eq a b = AllocatorTraits.eq b a := by
  unfold AllocatorTraits.eq
  cases hab : (a.id == b.id) <;> cases hba : (b.id == a.id) <;> simp_all

theorem AllocatorTraits.eq_trans (a b c : AllocatorTraits W) :
    AllocatorTraits.eq a b = true → AllocatorTraits.eq b c = true → AllocatorTraits.eq a c = true := by
  unfold AllocatorTraits.eq
  intro h1 h2
  have e1 : a.id = b.id := Nat.eq_of_beq_eq_true h1
  have e2 : b.id = c.id := Nat.eq_of_beq_eq_true h2
  simp [e1.trans e2]

/-- An allocator type as used by the adaptor: either a plain allocator (not
a `scoped_allocator_adaptor`) or another `scoped_allocator_adaptor`. -/
inductive AllocNode (W : Type) where
  /-- An allocator that is not a `scoped_allocator_adaptor`. -/
  | leaf (traits : AllocatorTraits W)
  /-- `scoped_allocator_adaptor<OuterAlloc>`: no inner allocators, the inner
  allocator is the adaptor itself. -/
  | adaptorNoInner (outer : AllocNode W)
  /-- `scoped_allocator_adaptor<OuterAlloc, InnerAllocs...>` with at least one
  inner allocator: `inner` denotes `scoped_allocator_adaptor<InnerAllocs...>`. -/
  | adaptor (outer : AllocNode W) (inner : AllocNode W)

instance : Inhabited (AllocNode W) := ⟨.leaf default⟩

/-! ## [allocator.adaptor.syn]/1 and [allocator.adaptor.types]: member types -/

/-- [allocator.adaptor.types]/1: `inner_allocator_type` is
`scoped_allocator_adaptor<OuterAlloc>` if `sizeof...(InnerAllocs)` is zero,
otherwise `scoped_allocator_adaptor<InnerAllocs...>`. -/
def AllocNode.innerAllocatorType : AllocNode W → AllocNode W
  | .adaptorNoInner outer => .adaptorNoInner outer
  | .adaptor _ inner => inner
  | a => a

/-- [allocator.adaptor.syn]/1: an adaptor instantiated with only one
allocator type is its own inner allocator. -/
theorem AllocNode.single_recursion (a : AllocNode W) :
    (AllocNode.adaptorNoInner a).innerAllocatorType = AllocNode.adaptorNoInner a := rfl

/-- The inner allocator object ([allocator.adaptor.members]/2): `*this` if
there are no inner allocators, otherwise the exposition-only `inner`. -/
def AllocNode.innerAllocator (a : AllocNode W) : AllocNode W :=
  AllocNode.innerAllocatorType a

/-- The outer allocator object ([allocator.adaptor.members]/3-4):
`outer_allocator()` returns `static_cast<OuterAlloc&>(*this)`. -/
def AllocNode.outerAllocator : AllocNode W → AllocNode W
  | .adaptorNoInner outer => outer
  | .adaptor outer _ => outer
  | a => a

/-- The allocators "within the adaptor" ([allocator.adaptor.cnstr]): the
outer allocator and the inner allocator objects, in order. -/
def AllocNode.components : AllocNode W → List (AllocNode W)
  | .adaptorNoInner outer => [outer]
  | .adaptor outer inner => [outer, inner]
  | a => [a]

/-! ## [allocator.adaptor.members]/1: `OUTERMOST` -/

/-- [allocator.adaptor.members]/1: `OUTERMOST(x)` is
`OUTERMOST(x.outer_allocator())` if the expression `x.outer_allocator()` is
valid and `x` otherwise. For a `scoped_allocator_adaptor` the expression is
valid and yields the outer allocator, which is an adaptor only if
`OuterAlloc` is itself a `scoped_allocator_adaptor`; hence the recursion is
structural on the chain of outer allocators and terminates. -/
def AllocNode.outermost : AllocNode W → AllocNode W
  | .leaf t => .leaf t
  | .adaptorNoInner outer => AllocNode.outermost outer
  | .adaptor outer _ => AllocNode.outermost outer

/-- [allocator.adaptor.members]/1: `OUTERMOST(x)` is
`OUTERMOST(x.outer_allocator())` for an adaptor. -/
theorem AllocNode.outermost_adaptorNoInner (outer : AllocNode W) :
    (AllocNode.adaptorNoInner outer).outermost = (AllocNode.adaptorNoInner outer).outerAllocator.outermost :=
  rfl

theorem AllocNode.outermost_adaptor (outer inner : AllocNode W) :
    (AllocNode.adaptor outer inner).outermost =
      (AllocNode.adaptor outer inner).outerAllocator.outermost := rfl

/-- The recursion terminates ([allocator.adaptor.members]/1, note):
`OUTERMOST(x)` is never a `scoped_allocator_adaptor`. -/
theorem AllocNode.outermost_isLeaf (a : AllocNode W) : ∃ t, a.outermost = .leaf t := by
  induction a with
  | leaf t => exact ⟨t, rfl⟩
  | adaptorNoInner outer ih => exact ih
  | adaptor outer inner ih => exact ih

/-- [allocator.adaptor.members]/1: `OUTERMOST_ALLOC_TRAITS(x)` is
`allocator_traits<remove_reference_t<decltype(OUTERMOST(x))>>`, i.e. the
traits of the outermost allocator. The last two cases are unreachable by
`AllocNode.outermost_isLeaf`. -/
def AllocNode.outermostTraits (a : AllocNode W) : AllocatorTraits W :=
  match a.outermost with
  | .leaf t => t
  | .adaptorNoInner _ => Inhabited.default
  | .adaptor _ _ => Inhabited.default

/-- [allocator.adaptor.members]/1: for an allocator that is not an adaptor,
`OUTERMOST(x)` is `x` and `OUTERMOST_ALLOC_TRAITS(x)` is `allocator_traits` of
`x` itself. -/
theorem AllocNode.outermostTraits_leaf (t : AllocatorTraits W) :
    (AllocNode.leaf t).outermostTraits = t := rfl

/-- [allocator.adaptor.members]/1: `OUTERMOST_ALLOC_TRAITS(x)` is the traits of
`OUTERMOST(x)`, which is not an adaptor. -/
theorem AllocNode.outermostTraits_outermost (a : AllocNode W) :
    a.outermostTraits = a.outermost.outermostTraits := by
  obtain ⟨t, e⟩ := AllocNode.outermost_isLeaf a
  simp only [AllocNode.outermostTraits, e, AllocNode.outermost]

/-- The traits of a `scoped_allocator_adaptor` ([allocator.adaptor.types],
[allocator.adaptor.members]). `usesArgs` stands for
`uses_allocator_construction_args` ([allocator.uses.construction]), applied to
the `id` of the inner allocator. -/
def AllocNode.traits (usesArgs : Nat → List Nat → List Nat) : AllocNode W → AllocatorTraits W
  | .leaf t => t
  | .adaptorNoInner outer =>
      let o := AllocNode.traits usesArgs outer
      { id := o.id
        propagateCopy := o.propagateCopy
        propagateMove := o.propagateMove
        propagateSwap := o.propagateSwap
        isAlwaysEqual := o.isAlwaysEqual
        allocate := fun n w => o.allocate n w
        deallocate := o.deallocate
        maxSize := o.maxSize
        construct := fun _ p args w =>
          (AllocNode.outermostTraits (.adaptorNoInner outer)).construct (o.id) p (usesArgs o.id args) w
        destroy := (AllocNode.outermostTraits (.adaptorNoInner outer)).destroy
        selectOnCopy := none }
  | .adaptor outer inner =>
      let o := AllocNode.traits usesArgs outer
      let i := AllocNode.traits usesArgs inner
      { id := o.id
        propagateCopy := o.propagateCopy || i.propagateCopy
        propagateMove := o.propagateMove || i.propagateMove
        propagateSwap := o.propagateSwap || i.propagateSwap
        isAlwaysEqual := o.isAlwaysEqual && i.isAlwaysEqual
        allocate := fun n w => o.allocate n w
        deallocate := o.deallocate
        maxSize := o.maxSize
        construct := fun _ p args w =>
          (AllocNode.outermostTraits (.adaptor outer inner)).construct (i.id) p (usesArgs i.id args) w
        destroy := (AllocNode.outermostTraits (.adaptor outer inner)).destroy
        selectOnCopy := none }

/-- [allocator.adaptor.types]/5: `is_always_equal` is `true_type` if
`allocator_traits<A>::is_always_equal::value` is `true` for every `A` in the
set of `OuterAlloc` and `InnerAllocs...`. -/
theorem AllocNode.traits_isAlwaysEqual (usesArgs : Nat → List Nat → List Nat)
    (outer inner : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptor outer inner)).isAlwaysEqual =
      ((AllocNode.traits usesArgs outer).isAlwaysEqual &&
        (AllocNode.traits usesArgs inner).isAlwaysEqual) := rfl

/-- [allocator.adaptor.types]/2: `propagate_on_container_copy_assignment` is
`true_type` if the trait is `true` for any `A` in the set of `OuterAlloc` and
`InnerAllocs...`. -/
theorem AllocNode.traits_propagateCopy (usesArgs : Nat → List Nat → List Nat)
    (outer inner : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptor outer inner)).propagateCopy =
      ((AllocNode.traits usesArgs outer).propagateCopy ||
        (AllocNode.traits usesArgs inner).propagateCopy) := rfl

/-- [allocator.adaptor.types]/2: for an adaptor without inner allocators the
flag is the outer allocator's. -/
theorem AllocNode.traits_propagateCopy_noInner (usesArgs : Nat → List Nat → List Nat)
    (outer : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptorNoInner outer)).propagateCopy =
      (AllocNode.traits usesArgs outer).propagateCopy := rfl

/-- [allocator.adaptor.types]/5: for an adaptor without inner allocators
`is_always_equal` is the outer allocator's. -/
theorem AllocNode.traits_isAlwaysEqual_noInner (usesArgs : Nat → List Nat → List Nat)
    (outer : AllocNode W) :
    (AllocNode.traits usesArgs (.adaptorNoInner outer)).isAlwaysEqual =
      (AllocNode.traits usesArgs outer).isAlwaysEqual := rfl

/-! ## [allocator.adaptor.cnstr]: constructors -/

/-- The constraints of the constructors of [allocator.adaptor.cnstr]
(`is_constructible_v<OuterAlloc, OuterA2>` and
`is_constructible_v<OuterAlloc, const OuterA2&>`), which are properties of
allocator *types* ([meta.type.syn], [allocator.traits]); they are parameters. -/
structure AdaptorConstraints (W : Type) where
  /-- `is_constructible_v<OuterAlloc, OuterA2>` for an adaptor of the given
  shape whose outer allocator has the second traits, given an argument with
  the third. -/
  constructibleFrom : AllocNode W → AllocatorTraits W → AllocatorTraits W → Bool
  /-- `is_constructible_v<OuterAlloc, const OuterA2&>`. -/
  constructibleFromConst : AllocNode W → AllocatorTraits W → AllocatorTraits W → Bool

/-- One `scoped_allocator_adaptor` object: its type and, in order, the outer
allocator object and the inner allocator object (if any). -/
structure ScopedAdaptor (W : Type) where
  /-- The type of the adaptor. -/
  shape : AllocNode W
  /-- The allocators within the adaptor. -/
  allocators : List (AllocatorTraits W)

instance : Inhabited (ScopedAdaptor W) := ⟨.leaf Inhabited.default, []⟩

variable (C : AdaptorConstraints W)

/-- [allocator.adaptor.cnstr]/1: the default constructor value-initializes
the `OuterAlloc` base class and the `inner` allocator object. -/
def ScopedAdaptor.default (shape : AllocNode W) : ScopedAdaptor W :=
  ⟨shape, shape.components.map fun _ => (Inhabited.default : AllocatorTraits W)⟩

/-- [allocator.adaptor.cnstr]/2-3: `scoped_allocator_adaptor(outerAlloc,
innerAllocs...)`. *Constraints*: `is_constructible_v<OuterAlloc, OuterA2>` is
`true` (otherwise the constructor is not usable). *Effects*: initializes the
`OuterAlloc` base class with `std::forward<OuterA2>(outerAlloc)` and `inner`
with `innerAllocs...`. -/
def ScopedAdaptor.build (shape : AllocNode W) (outerAlloc : AllocatorTraits W)
    (innerAllocs : List (AllocatorTraits W)) : Option (ScopedAdaptor W) :=
  if C.constructibleFrom shape outerAlloc shape.outermostTraits = true then
    some ⟨shape, outerAlloc :: innerAllocs⟩
  else
    none

theorem ScopedAdaptor.build_eq_some (shape : AllocNode W) (outerAlloc : AllocatorTraits W)
    (innerAllocs : List (AllocatorTraits W))
    (h : C.constructibleFrom shape outerAlloc shape.outermostTraits = true) :
    ScopedAdaptor.build C shape outerAlloc innerAllocs = some ⟨shape, outerAlloc :: innerAllocs⟩ := by
  simp only [ScopedAdaptor.build, h, ite_true]

/-- [allocator.adaptor.cnstr]/4: the copy constructor initializes each
allocator within the adaptor with the corresponding allocator from `other`. -/
def ScopedAdaptor.copy (other : ScopedAdaptor W) : ScopedAdaptor W :=
  ⟨other.shape, other.allocators⟩

/-- [allocator.adaptor.cnstr]/5: the move constructor move constructs each
allocator within the adaptor from the corresponding allocator of `other`; as
far as the traits of [allocator.traits] are concerned the result is a copy. -/
def ScopedAdaptor.move (other : ScopedAdaptor W) : ScopedAdaptor W :=
  ⟨other.shape, other.allocators⟩

/-- [allocator.adaptor.cnstr]/6-8: the converting constructors initialize each
allocator within the adaptor with the corresponding allocator (rvalue) from
`other`, provided `is_constructible_v<OuterAlloc, const OuterA2&>` resp.
`is_constructible_v<OuterAlloc, OuterA2>` holds. -/
def ScopedAdaptor.converting (const : Bool) (other : ScopedAdaptor W) :
    Option (ScopedAdaptor W) :=
  if (if const then
        C.constructibleFromConst other.shape other.allocators.head! other.shape.outermostTraits
      else
        C.constructibleFrom other.shape other.allocators.head! other.shape.outermostTraits) = true then
    some ⟨other.shape, other.allocators⟩
  else
    none

/-! ## [allocator.adaptor.members]: members -/

/-- [allocator.adaptor.members]/2: `inner_allocator()` returns `*this` if
`sizeof...(InnerAllocs)` is zero; otherwise, `inner`. -/
def ScopedAdaptor.innerAllocator' (x : ScopedAdaptor W) : ScopedAdaptor W :=
  match x.shape with
  | .adaptorNoInner _ => x
  | .adaptor _ inner => ⟨inner, x.allocators.tail!⟩
  | _ => x

/-- [allocator.adaptor.members]/3-4: `outer_allocator()` returns the outer
allocator. -/
def ScopedAdaptor.outerAllocator' (x : ScopedAdaptor W) : AllocatorTraits W :=
  x.allocators.head!

/-- [allocator.adaptor.members]/5-6: `allocate(n)` returns
`allocator_traits<OuterAlloc>::allocate(outer_allocator(), n)`. -/
def ScopedAdaptor.allocate (x : ScopedAdaptor W) (n : Nat) (w : W) :
    Except Exception (Block × W) :=
  (x.outerAllocator').allocate n w

/-- [allocator.adaptor.members]/7-8: `deallocate(p, n)` is
`allocator_traits<OuterAlloc>::deallocate(outer_allocator(), p, n)`. -/
def ScopedAdaptor.deallocate (x : ScopedAdaptor W) (p n : Nat) (w : W) : W :=
  (x.outerAllocator').deallocate p n w

/-- [allocator.adaptor.members]/9-10: `max_size()` returns
`allocator_traits<OuterAlloc>::max_size(outer_allocator())`. -/
def ScopedAdaptor.maxSize (x : ScopedAdaptor W) : Nat :=
  (x.outerAllocator').maxSize

/-- [allocator.adaptor.members]/11-12: `construct(p, args...)` is
`OUTERMOST_ALLOC_TRAITS(*this)::construct(OUTERMOST(*this), p,
forward(newargs)...)` where `newargs` is
`uses_allocator_construction_args<T>(inner_allocator(), forward(args)...)`. -/
def ScopedAdaptor.construct (usesArgs : Nat → List Nat → List Nat)
    (x : ScopedAdaptor W) (p : Nat) (args : List Nat) (w : W) : Throws W :=
  (AllocNode.traits usesArgs x.shape).construct (AllocNode.traits usesArgs x.shape.innerAllocator).id p
    (usesArgs (AllocNode.traits usesArgs x.shape.innerAllocator).id args) w

/-- [allocator.adaptor.members]/13: `destroy(p)` calls
`OUTERMOST_ALLOC_TRAITS(*this)::destroy(OUTERMOST(*this), p)`. -/
def ScopedAdaptor.destroy (x : ScopedAdaptor W) (p : Nat) (w : W) : W :=
  (x.shape.outermostTraits).destroy p w

/-- [allocator.adaptor.members]/14: `select_on_container_copy_construction()`
returns a new adaptor where each allocator `a1` within the adaptor is
initialized with `allocator_traits<A1>::select_on_container_copy_construction(a2)`,
where `a2` is the corresponding allocator in `*this`. -/
def ScopedAdaptor.selectOnCopy (x : ScopedAdaptor W) : ScopedAdaptor W :=
  ⟨x.shape, x.allocators.map (fun a => a.selectOnCopy.getD a)⟩

theorem ScopedAdaptor.selectOnCopy_shape (x : ScopedAdaptor W) :
    (x.selectOnCopy).shape = x.shape := rfl

/-! ## [scoped.adaptor.operators]: operators -/

/-- Equality of the allocators within two adaptors, position by position. -/
def List.traitsEq : List (AllocatorTraits W) → List (AllocatorTraits W) → Bool
  | [], [] => true
  | a :: as, b :: bs => AllocatorTraits.eq a b && List.traitsEq as bs
  | _, _ => false

/-- [scoped.adaptor.operators]/1: `operator==(a, b)` returns
`a.outer_allocator() == b.outer_allocator()` if `sizeof...(InnerAllocs)` is
zero, and additionally `a.inner_allocator() == b.inner_allocator()` otherwise. -/
def ScopedAdaptor.operatorEq (a b : ScopedAdaptor W) : Bool :=
  AllocatorTraits.eq (a.outerAllocator') (b.outerAllocator') &&
    (match a.shape with
      | .adaptorNoInner _ => true
      | _ => List.traitsEq (a.innerAllocator').allocators (b.innerAllocator').allocators)

/-- [scoped.adaptor.operators]/1: for an adaptor without inner allocators
only the outer allocators are compared. -/
theorem ScopedAdaptor.operatorEq_noInner (a b : ScopedAdaptor W)
    (h : a.shape = .adaptorNoInner (.leaf Inhabited.default)) :
    a.operatorEq b = AllocatorTraits.eq (a.outerAllocator') (b.outerAllocator') := by
  unfold ScopedAdaptor.operatorEq
  rw [h]
  simp

/-- Position-by-position equality of lists of allocators is reflexive. -/
theorem List.traitsEq_refl : ∀ as : List (AllocatorTraits W), List.traitsEq as as = true
  | [] => rfl
  | a :: rest => by unfold List.traitsEq; rw [AllocatorTraits.eq_refl]; exact List.traitsEq_refl rest

/-- Equality of adaptors is reflexive. -/
theorem ScopedAdaptor.operatorEq_refl (a : ScopedAdaptor W) : a.operatorEq a = true := by
  unfold ScopedAdaptor.operatorEq
  rw [AllocatorTraits.eq_refl]
  cases hs : a.shape with
  | leaf t =>
    simp only [hs, ScopedAdaptor.innerAllocator']
    exact List.traitsEq_refl _
  | adaptorNoInner outer => simp
  | adaptor outer inner =>
    simp only [hs, ScopedAdaptor.innerAllocator']
    exact List.traitsEq_refl _

/-- Equality of adaptors of the same shape (the same `InnerAllocs...`, as in
[scoped.adaptor.operators]/1) is symmetric. -/
theorem ScopedAdaptor.operatorEq_symm (a b : ScopedAdaptor W) (h : a.shape = b.shape) :
    a.operatorEq b = b.operatorEq a := by
  have comm : ∀ as bs : List (AllocatorTraits W), List.traitsEq as bs = List.traitsEq bs as := by
    intro as bs
    induction as generalizing bs with
    | nil => cases bs <;> rfl
    | cons a rest ih =>
      cases bs with
      | nil => rfl
      | cons b rest' =>
        rw [List.traitsEq, List.traitsEq, AllocatorTraits.eq_symm]
        rw [ih rest']
  cases b with
  | mk shape allocators =>
    subst h
    simp [ScopedAdaptor.operatorEq, AllocatorTraits.eq_symm, comm, ScopedAdaptor.innerAllocator']

end CppStd.Memory.Part05
