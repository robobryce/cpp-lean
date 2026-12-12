import CppStd.U.Memory05.MemoryResource

/-!
# [mem.poly.allocator.class]: class template `polymorphic_allocator`

`polymorphic_allocator<Tp>` holds a single exposition-only member
`memory_rsrc`. Its member functions are total functions over a world `W`
through the `memory_resource` interface `ResourceOps W`, and over the core
language operations (construction, destruction, `sizeof`, `alignof`,
`numeric_limits<size_t>::max()`), which are parameters owned by other clauses.
-/

namespace CppStd.Memory05

/-! ## Implementation and core-language parameters -/

/-- Core-language and implementation quantities that [mem.poly.allocator.mem]
defers to other subclauses. -/
structure TypeLayout where
  /-- `numeric_limits<size_t>::max()` ([numeric.limits], `size_t` from
  [support.c.headers]). -/
  sizeTMax : Nat
  /-- `sizeof(T)` ([expr.sizeof]). -/
  sizeof : CppType → Nat
  /-- `alignof(T)` ([expr.alignof]). -/
  alignof : CppType → Nat
  /-- `size_t` can represent at least 0 and 1. -/
  sizeTMax_pos : 0 < sizeTMax
  /-- `sizeof` of any type is at least 1 ([expr.sizeof]/2). -/
  sizeof_pos : ∀ t, 1 ≤ sizeof t
  /-- The alignment of a type is a power of two ([expr.alignof], [basic.align]). -/
  alignof_powerOfTwo : ∀ t, isPowerOfTwo (alignof t) = true

/-- The default argument `alignof(max_align_t)` of `allocate_bytes` and
`deallocate_bytes` ([support.c.headers], `max_align_t`). -/
def TypeLayout.maxAlign (L : TypeLayout) : Nat :=
  L.alignof (.fundamental .longDouble)

/-! ## [mem.poly.allocator.class.general]: general -/

/-- An object of `polymorphic_allocator<Tp>` ([mem.poly.allocator.class.general],
synopsis): the exposition-only `memory_rsrc`. -/
structure PolymorphicAllocator (T : CppType) where
  /-- `memory_resource* memory_rsrc`. -/
  memory_rsrc : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [mem.poly.allocator.class.general]/1-2: the condition on the template
argument under which the specialization meets the *Allocator* requirements
([allocator.requirements.general]) and the allocator completeness requirements
([allocator.requirements.completeness]): `Tp` is a cv-unqualified object type. -/
def IsCvUnqualifiedObject (T : QualType) : Prop :=
  T.cv = CV.none ∧ T.ty.isObjectType = true

/-- [mem.poly.allocator.class.general]/1: the part of the *Allocator*
requirements ([allocator.requirements.general], Table) that this clause
determines for `polymorphic_allocator<T>`, given the world's operations. -/
structure MeetsAllocatorRequirements (L : TypeLayout) {W : Type} (ops : ResourceOps W)
    (T : QualType) : Prop where
  /-- The template argument is a cv-unqualified object type. -/
  object : IsCvUnqualifiedObject T
  /-- `a == b` is an equivalence relation (Allocator requirements, Table
  [allocator.requirements.general]); it is inherited from `memory_resource`
  equality: reflexivity, -/
  equal_refl : ∀ (a : PolymorphicAllocator T.ty) (w : W),
      ops.isEqual a.memory_rsrc a.memory_rsrc w = true
  /-- symmetry, -/
  equal_symm : ∀ (a b : PolymorphicAllocator T.ty) (w : W),
      ops.isEqual a.memory_rsrc b.memory_rsrc w = true →
      ops.isEqual b.memory_rsrc a.memory_rsrc w = true
  /-- and transitivity. -/
  equal_trans : ∀ (a b c : PolymorphicAllocator T.ty) (w : W),
      ops.isEqual a.memory_rsrc b.memory_rsrc w = true →
      ops.isEqual b.memory_rsrc c.memory_rsrc w = true →
      ops.isEqual a.memory_rsrc c.memory_rsrc w = true
  /-- `allocate(n)` returns storage for `n` objects of `value_type`, i.e. at
  least `n * sizeof(T)` bytes aligned to `alignof(T)` (Table
  [allocator.requirements.general]). -/
  allocate_storage : ∀ (a : PolymorphicAllocator T.ty) n w,
      ops.allocate a.memory_rsrc (n * L.sizeof T.ty) (L.alignof T.ty) w = Except.ok (blk, w') →
      blk.alignment = L.alignof T.ty ∧ blk.addr % L.alignof T.ty = 0

/-! ## [mem.poly.allocator.ctor]: constructors -/

variable {W : Type} (ops : ResourceOps W) (L : TypeLayout)

/-- [mem.poly.allocator.ctor]/1: `polymorphic_allocator()` sets
`memory_rsrc` to `get_default_resource()`. -/
def PolymorphicAllocator.mkDefault (T : CppType) (w : W) : PolymorphicAllocator T :=
  ⟨ops.getDefault w⟩

/-- [mem.poly.allocator.ctor]/2: precondition of `polymorphic_allocator(r)`:
`r` is non-null. -/
def CtorPrecondition (r : Nat) : Prop := r ≠ null

/-- [mem.poly.allocator.ctor]/2-4: `polymorphic_allocator(r)` sets
`memory_rsrc` to `r` and throws nothing. -/
def PolymorphicAllocator.ofResource (T : CppType) (r : Nat) : PolymorphicAllocator T := ⟨r⟩

/-- [mem.poly.allocator.ctor]/2 note: the constructor provides an implicit
conversion from `memory_resource*`, i.e. it is not `explicit`: the conversion
is the function `PolymorphicAllocator.ofResource`. -/
theorem PolymorphicAllocator.ofResource_nonExplicit (T : CppType) (r : Nat) :
    (PolymorphicAllocator.ofResource T r).memory_rsrc = r := rfl

/-- [mem.poly.allocator.ctor]/5: `polymorphic_allocator(const
polymorphic_allocator<U>& other)` sets `memory_rsrc` to `other.resource()`. -/
def PolymorphicAllocator.mkConverting (T U : CppType) (other : PolymorphicAllocator U) :
    PolymorphicAllocator T := ⟨other.memory_rsrc⟩

/-- [mem.poly.allocator.class.general], synopsis: `memory_rsrc` is preserved
by the converting constructor. -/
theorem PolymorphicAllocator.mkConverting_resource (T U : CppType)
    (other : PolymorphicAllocator U) :
    (PolymorphicAllocator.mkConverting T U other).memory_rsrc = other.memory_rsrc := rfl

/-- [mem.poly.allocator.class.general], synopsis: copy construction is
defaulted, so a copy has the same `memory_rsrc`. -/
theorem PolymorphicAllocator.copy_resource (T : CppType) (a : PolymorphicAllocator T) :
    (PolymorphicAllocator.ofResource T a.memory_rsrc).memory_rsrc = a.memory_rsrc := rfl

/-! ## [mem.poly.allocator.mem]: member functions -/

/-- The size overflow test of `allocate` and `allocate_object`:
`numeric_limits<size_t>::max() / sizeof(T) < n`. -/
def sizeOverflow (L : TypeLayout) (T : CppType) (n : Nat) : Bool :=
  decide (L.sizeTMax / L.sizeof T < n)
theorem sizeOverflow_false_iff (L : TypeLayout) (T : CppType) (n : Nat) :
    sizeOverflow L T n = false ↔ n * L.sizeof T ≤ L.sizeTMax := by
  rw [sizeOverflow, ← Bool.not_eq_true, decide_eq_true_eq, ← Nat.not_le,
    Nat.le_div_iff_mul_le (L.sizeof_pos T)]
  omega

theorem sizeOverflow_true_iff (L : TypeLayout) (T : CppType) (n : Nat) :
    sizeOverflow L T n = true ↔ L.sizeTMax < n * L.sizeof T := by
  rw [sizeOverflow, decide_eq_true_eq, ← Nat.not_le,
    Nat.le_div_iff_mul_le (L.sizeof_pos T)]
  omega

/-- [mem.poly.allocator.mem]/1: `allocate(n)`. If
`numeric_limits<size_t>::max() / sizeof(Tp) < n` it throws
`bad_array_new_length`; otherwise it is equivalent to
`static_cast<Tp*>(memory_rsrc->allocate(n * sizeof(Tp), alignof(Tp)))`. -/
def PolymorphicAllocator.allocate (T : CppType) (a : PolymorphicAllocator T) (n : Nat)
    (w : W) : Throws (Block × W) :=
  if sizeOverflow L T n then
    Except.error .badArrayNewLength
  else
    ops.allocate a.memory_rsrc (n * L.sizeof T) (L.alignof T) w

/-- [mem.poly.allocator.mem]/1: the overflow case throws
`bad_array_new_length` without calling the resource. -/
theorem PolymorphicAllocator.allocate_overflow {T : CppType} {a : PolymorphicAllocator T}
    {n : Nat} {w : W} (h : L.sizeTMax / L.sizeof T < n) :
    PolymorphicAllocator.allocate ops L T a n w = Except.error .badArrayNewLength := by
  unfold PolymorphicAllocator.allocate
  have hle : ¬ n ≤ L.sizeTMax / L.sizeof T := Nat.not_le_of_lt h
  rw [Nat.le_div_iff_mul_le (L.sizeof_pos T)] at hle
  rw [sizeOverflow_true_iff L T n |>.mpr (by omega)]
  simp

/-- [mem.poly.allocator.mem]/1: the non-overflow case forwards to
`memory_rsrc->allocate(n * sizeof(Tp), alignof(Tp))`. -/
theorem PolymorphicAllocator.allocate_noOverflow {T : CppType} {a : PolymorphicAllocator T}
    {n : Nat} {w : W} (h : n * L.sizeof T ≤ L.sizeTMax) :
    PolymorphicAllocator.allocate ops L T a n w =
      ops.allocate a.memory_rsrc (n * L.sizeof T) (L.alignof T) w := by
  unfold PolymorphicAllocator.allocate
  rw [sizeOverflow_false_iff L T n |>.mpr h]
  simp

/-- [mem.poly.allocator.mem]/2-4: `deallocate(p, n)` is equivalent to
`memory_rsrc->deallocate(p, n * sizeof(Tp), alignof(Tp))`; it throws nothing.
Precondition: `p` was allocated from a memory resource `x` equal to
`*memory_rsrc` using `x.allocate(n * sizeof(Tp), alignof(Tp))`. -/
def PolymorphicAllocator.deallocate (T : CppType) (a : PolymorphicAllocator T) (p n : Nat)
    (w : W) : W :=
  ops.deallocate a.memory_rsrc p (n * L.sizeof T) (L.alignof T) w

/-- [mem.poly.allocator.mem]/5-6: `allocate_bytes(nbytes, alignment)` is
equivalent to `return memory_rsrc->allocate(nbytes, alignment);`. -/
def PolymorphicAllocator.allocateBytes (a : PolymorphicAllocator T) (nbytes alignment : Nat)
    (w : W) : Throws (Block × W) :=
  ops.allocate a.memory_rsrc nbytes alignment w

/-- `allocate_bytes(nbytes)`: the default argument is `alignof(max_align_t)`. -/
def PolymorphicAllocator.allocateBytesDefault (a : PolymorphicAllocator T) (nbytes : Nat)
    (w : W) : Throws (Block × W) :=
  PolymorphicAllocator.allocateBytes ops a nbytes L.maxAlign w

/-- [mem.poly.allocator.mem]/7-8: `deallocate_bytes(p, nbytes, alignment)` is
equivalent to `memory_rsrc->deallocate(p, nbytes, alignment)`. -/
def PolymorphicAllocator.deallocateBytes (a : PolymorphicAllocator T) (p nbytes alignment : Nat)
    (w : W) : W :=
  ops.deallocate a.memory_rsrc p nbytes alignment w

/-- `deallocate_bytes(p, nbytes)`: the default argument is `alignof(max_align_t)`. -/
def PolymorphicAllocator.deallocateBytesDefault (a : PolymorphicAllocator T) (p nbytes : Nat)
    (w : W) : W :=
  PolymorphicAllocator.deallocateBytes ops a p nbytes L.maxAlign w

/-- [mem.poly.allocator.mem]/9-10: `allocate_object<T>(n)` allocates memory
suitable for holding an array of `n` objects of type `T`: throws
`bad_array_new_length` on overflow, otherwise `static_cast<T*>(allocate_bytes(n
* sizeof(T), alignof(T)))`. -/
def PolymorphicAllocator.allocateObject (T : CppType) (a : PolymorphicAllocator U) (n : Nat)
    (w : W) : Throws (Block × W) :=
  if sizeOverflow L T n then
    Except.error .badArrayNewLength
  else
    PolymorphicAllocator.allocateBytes ops a (n * L.sizeof T) (L.alignof T) w

/-- [mem.poly.allocator.mem]/11-12: `deallocate_object<T>(p, n)` is
equivalent to `deallocate_bytes(p, n * sizeof(T), alignof(T))`. -/
def PolymorphicAllocator.deallocateObject (T : CppType) (a : PolymorphicAllocator U) (p n : Nat)
    (w : W) : W :=
  PolymorphicAllocator.deallocateBytes ops a p (n * L.sizeof T) (L.alignof T) w

/-- Core-language construction and destruction of objects, as used by
`construct`, `destroy`, `new_object` and `delete_object`. -/
structure ObjectOperations (W : Type) where
  /-- Uses-allocator construction ([allocator.uses.construction]) of a `T`
  object in the storage at `p` with allocator `a` and constructor arguments
  `args` ([mem.poly.allocator.mem]/11). -/
  construct : (T : CppType) → (a : PolymorphicAllocator T) → (p : Nat) → (args : List Nat) →
      W → Throws W
  /-- `p->~T()` ([mem.poly.allocator.mem]/13). -/
  destroy : (T : CppType) → (p : Nat) → W → W

/-- [mem.poly.allocator.mem]/10, /12: `construct(p, args)`. *Mandates*:
uses-allocator construction of `T` with allocator `*this` and constructor
arguments `std::forward<Args>(args)...` is well-formed (`U.wellFormed`).
*Effects*: constructs a `T` object in the storage whose address is
represented by `p` by uses-allocator construction. *Throws*: nothing unless the
constructor for `T` throws. -/
def PolymorphicAllocator.construct (U : ObjectOperations W) (T : CppType)
    (a : PolymorphicAllocator T) (p : Nat) (args : List Nat) (w : W) : Throws W :=
  U.construct T a p args w

/-- [mem.poly.allocator.mem]/13: `destroy(p)` is equivalent to `p->~T()`. -/
def PolymorphicAllocator.destroy (U : ObjectOperations W) (T : CppType) (p : Nat) (w : W) : W :=
  U.destroy T p w

/-- [mem.poly.allocator.mem]/14-16: `new_object<T>(ctor_args...)` allocates and
constructs an object of type `T`: equivalent to
```
T* p = allocate_object<T>();
try { construct(p, std::forward<CtorArgs>(ctor_args)...); }
catch (...) { deallocate_object(p); throw; }
return p;
``` -/
def PolymorphicAllocator.newObjectAux (U : ObjectOperations W) (T : CppType)
    (a : PolymorphicAllocator T) (args : List Nat) (w : W) : Except Exception Nat × W :=
  match PolymorphicAllocator.allocateObject ops L T a 1 w with
  | Except.error e => (Except.error e, w)
  | Except.ok (blk, w1) =>
    match PolymorphicAllocator.construct U T a blk.addr args w1 with
    | Except.ok w2 => (Except.ok blk.addr, w2)
    | Except.error e =>
      (Except.error e, PolymorphicAllocator.deallocateObject ops L T a blk.addr 1 w1)

/-- [mem.poly.allocator.mem]/14-16: the result of `new_object`. -/
def PolymorphicAllocator.newObject (U : ObjectOperations W) (T : CppType)
    (a : PolymorphicAllocator T) (args : List Nat) (w : W) : Throws (Nat × W) :=
  match PolymorphicAllocator.newObjectAux ops L U T a args w with
  | (Except.ok p, w') => Except.ok (p, w')
  | (Except.error e, _) => Except.error e

/-- [mem.poly.allocator.mem]/14-16: if the constructor throws, the storage is
released with `deallocate_object(p)` before the exception is rethrown. -/
theorem PolymorphicAllocator.newObject_ctorThrows {U : ObjectOperations W} {T : CppType}
    {a : PolymorphicAllocator T} {args : List Nat} {w w1 : W} {blk : Block} {e : Exception}
    (ha : PolymorphicAllocator.allocateObject ops L T a 1 w = Except.ok (blk, w1))
    (hc : PolymorphicAllocator.construct U T a blk.addr args w1 = Except.error e) :
    PolymorphicAllocator.newObjectAux ops L U T a args w =
      (Except.error e, PolymorphicAllocator.deallocateObject ops L T a blk.addr 1 w1) := by
  simp only [PolymorphicAllocator.newObjectAux, ha, hc]

/-- [mem.poly.allocator.mem]/17-18: `delete_object<T>(p)` is equivalent to
`destroy(p); deallocate_object(p);`. -/
def PolymorphicAllocator.deleteObject (U : ObjectOperations W) (T : CppType)
    (a : PolymorphicAllocator T) (p : Nat) (w : W) : W :=
  PolymorphicAllocator.deallocateObject ops L T a p 1 (U.destroy T p w)

/-- [mem.poly.allocator.mem]/14-16: the object is constructed in the storage
returned by `allocate_object<T>()` and `p` is that storage's address. -/
theorem PolymorphicAllocator.newObject_returns_storage {U : ObjectOperations W} {T : CppType}
    {a : PolymorphicAllocator T} {args : List Nat} {w w1 w2 : W} {blk : Block}
    (ha : PolymorphicAllocator.allocateObject ops L T a 1 w = Except.ok (blk, w1))
    (hc : PolymorphicAllocator.construct U T a blk.addr args w1 = Except.ok w2) :
    PolymorphicAllocator.newObject ops L U T a args w = Except.ok (blk.addr, w2) := by
  simp only [PolymorphicAllocator.newObject, PolymorphicAllocator.newObjectAux, ha, hc]

/-- [mem.poly.allocator.mem]/19-20: `select_on_container_copy_construction()`
returns `polymorphic_allocator()`; the memory resource is not propagated. -/
def PolymorphicAllocator.selectOnContainerCopyConstruction (T : CppType)
    (_a : PolymorphicAllocator T) (w : W) : PolymorphicAllocator T :=
  PolymorphicAllocator.mkDefault ops T w

/-- [mem.poly.allocator.mem]/21-22: `resource()` returns `memory_rsrc`. -/
def PolymorphicAllocator.resource (T : CppType) (a : PolymorphicAllocator T) : Nat :=
  a.memory_rsrc

/-! ## [mem.poly.allocator.eq]: equality -/

/-- [mem.poly.allocator.eq]/1: `operator==(a, b)` returns `*a.resource() ==
*b.resource()`, i.e. `memory_resource` equality ([mem.res.eq]) of the two
resources. -/
def PolymorphicAllocator.operatorEq (a : PolymorphicAllocator T1) (b : PolymorphicAllocator T2)
    (w : W) : Bool :=
  ops.isEqual a.memory_rsrc b.memory_rsrc w

theorem PolymorphicAllocator.operatorEq_refl (a : PolymorphicAllocator T1) (w : W)
    (h : ∀ r w, ops.isEqual r r w = true) :
    PolymorphicAllocator.operatorEq ops a a w = true := h _ _

end CppStd.Memory05
