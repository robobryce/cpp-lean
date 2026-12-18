import CppStd.Memory.Part05.Basic

/-!
# [mem.res.class]: class `memory_resource`

The public member functions of `memory_resource` are specified for every class
derived from it (`MemoryResourceClass W`), and the requirements on the private
virtual functions are recorded in `ConformsToMemoryResource` (Basic.lean).
-/

namespace CppStd.Memory.Part05

/-! ## [mem.res.class.general]: synopsis -/

/-- Implementation-defined quantities used by [mem.res]. -/
structure MemoryLayout where
  /-- `alignof(max_align_t)`, the value of the exposition-only
  `memory_resource::max_align` and of `alignof(max_align_t)` in
  [mem.poly.allocator.mem] (`max_align_t` is defined in [support.c.headers]). -/
  maxAlign : Nat
  /-- Fundamental alignment is a power of two ([basic.align]). -/
  maxAlign_powerOfTwo : isPowerOfTwo maxAlign = true

section
variable {W : Type} (C : MemoryResourceClass W) (L : MemoryLayout)

/-! ## [mem.res.public]: public member functions -/

/-- The result of `memory_resource::allocate`: the allocated storage, a
pointer to a suitable created object in it, the new state and world. -/
structure Allocation (S : Type) (W : Type) where
  /-- Allocated region of storage. -/
  storage : Block
  /-- A pointer to a suitable created object in the allocated region of
  storage ([intro.object]). -/
  object : SuitableObject storage
  /-- State of the resource after the call. -/
  state : S
  /-- World after the call. -/
  world : W

/-- [mem.res.public]/1-3: `allocate(bytes, alignment)` allocates storage by
calling `do_allocate(bytes, alignment)` and implicitly creates objects within
the allocated region of storage; it throws what and when `do_allocate`
throws. -/
def MemoryResourceClass.allocate (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (bytes alignment : Nat) : Throws (Allocation C.State W) :=
  (C.doAllocate ops w this s bytes alignment).map fun (blk, s', w') =>
    ⟨blk, ⟨blk.addr, ⟨Nat.le_refl _, Nat.le_add_right _ _⟩⟩, s', w'⟩

/-- `allocate(bytes)`: the default argument is `max_align`
([mem.res.class.general], synopsis). -/
def MemoryResourceClass.allocateDefault (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (bytes : Nat) : Throws (Allocation C.State W) :=
  C.allocate ops w this s bytes L.maxAlign

/-- [mem.res.public]/3: `allocate` throws exactly what `do_allocate` throws. -/
theorem MemoryResourceClass.allocate_throws (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (bytes alignment : Nat) (e : Exception) :
    C.doAllocate ops w this s bytes alignment = Except.error e →
    C.allocate ops w this s bytes alignment = Except.error e := by
  intro h; rw [MemoryResourceClass.allocate, h]; rfl

/-- [mem.res.public]/2: a successful `allocate` returns a pointer to a
suitable created object lying in the allocated region of storage. -/
theorem MemoryResourceClass.allocate_object_within {ops : ResourceOps W} {w : W} {this : Nat}
    {s : C.State} {bytes alignment : Nat} (r : Allocation C.State W)
    (h : C.allocate ops w this s bytes alignment = Except.ok r) :
    r.storage.addr ≤ r.object.ptr ∧ r.object.ptr ≤ r.storage.addr + r.storage.size := by
  rw [MemoryResourceClass.allocate] at h
  cases hd : C.doAllocate ops w this s bytes alignment with
  | error e => rw [hd] at h; contradiction
  | ok a =>
    obtain ⟨blk, _, _⟩ := a
    rw [hd] at h
    cases h
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

/-- `deallocate(p, bytes, alignment)` ([mem.res.public]/4): equivalent to
`do_deallocate(p, bytes, alignment)`. Throws nothing ([mem.res.private]/6). -/
def MemoryResourceClass.deallocate (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (p bytes alignment : Nat) : C.State × W :=
  C.doDeallocate ops w this s p bytes alignment

/-- [mem.res.public]/4: `deallocate` is `do_deallocate`. -/
theorem MemoryResourceClass.deallocate_eq (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (p bytes alignment : Nat) :
    C.deallocate ops w this s p bytes alignment = C.doDeallocate ops w this s p bytes alignment :=
  rfl

/-- `deallocate(p, bytes)`: the default argument is `max_align`. -/
def MemoryResourceClass.deallocateDefault (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (p bytes : Nat) : C.State × W :=
  C.deallocate ops w this s p bytes L.maxAlign


/-- `is_equal(other)` ([mem.res.public]/5): equivalent to
`return do_is_equal(other);`. -/
def MemoryResourceClass.is_equal (this : Nat) (s : C.State) (other : Nat) : Bool :=
  C.doIsEqual this s other

/-- [mem.res.class.general], synopsis: `~memory_resource()` destroys this
`memory_resource`. The base class has no state of its own beyond the derived
object's, so destruction of the base subobject is the identity on the world. -/
def MemoryResourceClass.destroyBase (w : W) : W := w

/-! ## [mem.res.private]: private virtual member functions -/

/-- [mem.res.private]/1: precondition of `do_allocate`: `alignment` is a
power of two. -/
def DoAllocatePrecondition (alignment : Nat) : Prop := isPowerOfTwo alignment = true

/-- [mem.res.private]/3: the return requirement of `do_allocate` for a derived
class: a pointer to allocated storage of at least `bytes` bytes, aligned to
`alignment`. -/
def DoAllocateReturns (blk : Block) (bytes alignment : Nat) : Prop :=
  Satisfies blk bytes alignment

/-- [mem.res.private]/4, /6: precondition and exception specification of
`do_deallocate(p, bytes, alignment)` for the object `(this, s)` of class `C`:
`p` was returned from a prior `allocate(bytes, alignment)` on a memory
resource equal to `*this` and not yet deallocated; it throws nothing. -/
def DoDeallocateContract (C : MemoryResourceClass W) (_this : Nat) (s : C.State)
    (p bytes alignment : Nat) : Prop :=
  DeallocatePrecondition C s p bytes alignment

/-- A derived class that satisfies the contract of [mem.res.private]. -/
abbrev DerivesCorrectly {W : Type} (C : MemoryResourceClass W)
    (lookup : W → Nat → Option (AnyResource W)) : Prop :=
  ConformsToMemoryResource C lookup

/-- [mem.res.private]/3 as a property of the public `allocate`: if the class
conforms, every successful `allocate` with a power-of-two alignment yields
storage of at least `bytes` bytes aligned to `alignment`. -/
theorem MemoryResourceClass.allocate_returns {lookup : W → Nat → Option (AnyResource W)}
    (hC : ConformsToMemoryResource C lookup) (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) (bytes alignment : Nat) (hp : isPowerOfTwo alignment = true)
    (r : Allocation C.State W)
    (h : C.allocate ops w this s bytes alignment = Except.ok r) :
    Satisfies r.storage bytes alignment := by
  rw [MemoryResourceClass.allocate] at h
  cases hd : C.doAllocate ops w this s bytes alignment with
  | error e => rw [hd] at h; contradiction
  | ok a =>
    rw [hd] at h
    cases a
    cases h
    exact hC.doAllocate_returns ops w this s bytes alignment hp hd

/-! ## [mem.res.eq]: equality -/

/-- [mem.res.eq]/1: `operator==(a, b)` returns `&a == &b || a.is_equal(b)`. -/
def MemoryResourceClass.operatorEq (_ops : ResourceOps W) (_w : W) (this that : Nat)
    (s : C.State) : Bool :=
  this == that || C.is_equal this s that

/-- [mem.res.eq]/1: the two operands may have different most-derived types; the
left operand's `do_is_equal` is called. -/
theorem MemoryResourceClass.operatorEq_spec (_ops : ResourceOps W) (_w : W) (this that : Nat)
    (s : C.State) :
    C.operatorEq ops w this that s = C.operatorEq ops w this that s ∧
      C.operatorEq ops w this that s = (this == that || C.doIsEqual this s that) :=
  ⟨rfl, rfl⟩

/-- Two references to the same object compare equal, whatever the class
answers for distinct objects. -/
theorem MemoryResourceClass.operatorEq_self (ops : ResourceOps W) (w : W) (this : Nat)
    (s : C.State) : C.operatorEq ops w this this s = true := by
  unfold MemoryResourceClass.operatorEq
  rw [beq_self_eq_true, Bool.true_or]

/-- For objects at distinct addresses, equality is exactly `do_is_equal`. -/
theorem MemoryResourceClass.operatorEq_distinct (ops : ResourceOps W) (w : W) (this that : Nat)
    (s : C.State) (h : this ≠ that) :
    C.operatorEq ops w this that s = C.doIsEqual this s that := by
  unfold MemoryResourceClass.operatorEq MemoryResourceClass.is_equal
  cases hb : (this == that) with
  | false => rw [Bool.false_or]
  | true =>
    exfalso
    exact h (Nat.eq_of_beq_eq_true hb)

/-- [mem.res.eq]/1 on objects of any class: `a == b` is `&a == &b` or
`a.is_equal(b)`. -/
def ResourceOps.operatorEq (ops : ResourceOps W) (w : W) (a b : Nat) : Bool :=
  a == b || ops.isEqual a b w

/-- The operations of a world are those of the classes of the objects living
in it: `ResourceOps` is the `memory_resource` public interface applied to
the object at the given address. -/
structure ResourceOpsConforms (ops : ResourceOps W)
    (lookup : W → Nat → Option (AnyResource W)) : Prop where
  /-- `r->allocate` is `do_allocate` of the object at `r`. -/
  allocate : ∀ w r bytes alignment, lookup w r = some ⟨C, s⟩ →
      ops.allocate r bytes alignment w =
        (C.doAllocate ops w r s bytes alignment).map fun (blk, _s', w') => (blk, w')
  /-- `r->deallocate` is `do_deallocate` of the object at `r`. -/
  deallocate : ∀ w r p bytes alignment, lookup w r = some ⟨C, s⟩ →
      ops.deallocate r p bytes alignment w = (C.doDeallocate ops w r s p bytes alignment).2
  /-- `*r == *other` is `&r == &other || r->is_equal(other)`. -/
  isEqual : ∀ w r other, lookup w r = some ⟨C, s⟩ →
      ops.isEqual r other w = (r == other || C.doIsEqual r s other)

end
