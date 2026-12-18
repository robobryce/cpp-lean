import CppStd.Ranges.Part09.Types

/-!
# [coro.generator.promise] `operator new` and `operator delete`

Paragraphs 17–22 of [coro.generator.promise]: selection of the allocator
types `A` and `B`, the *Mandates*, and the allocation/deallocation effects on
an abstract heap of allocated blocks.
-/

namespace CppStd.Ranges.Part09

/-- [coro.generator.promise] synopsis: the three `operator new` overloads. -/
inductive NewOverload where
  /-- `operator new(size_t size)` -/
  | plain
  /-- `operator new(size_t size, allocator_arg_t, const Alloc& alloc, const Args&...)` -/
  | allocArg
  /-- `operator new(size_t size, const This&, allocator_arg_t, const Alloc& alloc,
  const Args&...)` -/
  | thisAllocArg
  deriving Repr, DecidableEq

/-- [coro.generator.promise]/17: the overloads with a template parameter
`Alloc` (equivalently, with a function parameter `alloc`, paragraph 19). -/
def NewOverload.hasAlloc : NewOverload → Bool
  | .plain => false
  | .allocArg | .thisAllocArg => true

/-- [coro.generator.promise] synopsis: the *requires-clause* of
`operator new(size_t)`: `same_as<Allocator, void> || default_initializable<Allocator>`.
The other overloads are unconstrained. -/
def NewOverload.constraints (env : TypeEnv) (a : GeneratorArgs) : NewOverload → Prop
  | .plain => isExactlyVoid a.Allocator = true ∨ env.defaultInitializable a.Allocator
  | .allocArg | .thisAllocArg => True

/-- [coro.generator.promise]/17: `A` is `Allocator` if it is not `void`;
`Alloc` for the overloads with a template parameter `Alloc`; and
`allocator<void>` otherwise. -/
def allocatorA (env : TypeEnv) (a : GeneratorArgs) (ov : NewOverload) (Alloc : QualType) :
    QualType :=
  if isExactlyVoid a.Allocator = false then a.Allocator
  else if ov.hasAlloc then Alloc
  else env.stdAllocatorVoid

/-- Implementation quantities used by [coro.generator.promise]/17–20. -/
structure AllocImpl where
  /-- [cpp.predefined]: `__STDCPP_DEFAULT_NEW_ALIGNMENT__`. -/
  defaultNewAlignment : Nat
  defaultNewAlignment_pos : 0 < defaultNewAlignment
  /-- [expr.sizeof]: size of a type. -/
  sizeOf : QualType → Nat
  /-- [expr.alignof]: alignment of a type. -/
  alignOf : QualType → Nat
  /-- [coro.generator.promise]/17: the unspecified type `U`. -/
  U : QualType
  /-- [coro.generator.promise]/17: the size of `U` is
  `__STDCPP_DEFAULT_NEW_ALIGNMENT__`. -/
  sizeOf_U : sizeOf U = defaultNewAlignment
  /-- [coro.generator.promise]/17: the alignment of `U` is
  `__STDCPP_DEFAULT_NEW_ALIGNMENT__`. -/
  alignOf_U : alignOf U = defaultNewAlignment

/-- [coro.generator.promise]/17: `B` is
`allocator_traits<A>::rebind_alloc<U>`. -/
def allocatorB (env : TypeEnv) (I : AllocImpl) (a : GeneratorArgs) (ov : NewOverload)
    (Alloc : QualType) : QualType :=
  env.rebindAlloc (allocatorA env a ov Alloc) I.U

/-- [coro.generator.promise]/18 *Mandates*: `allocator_traits<B>::pointer` is
a pointer type; for the overloads with a template parameter `Alloc`,
`same_as<Allocator, void> || convertible_to<const Alloc&, Allocator>` is
modeled. -/
def newMandates (env : TypeEnv) (I : AllocImpl) (a : GeneratorArgs) (ov : NewOverload)
    (Alloc : QualType) : Requirement where
  holds :=
    (env.allocatorPointer (allocatorB env I a ov Alloc)).ty.isPointer = true ∧
    (ov.hasAlloc = true →
      isExactlyVoid a.Allocator = true ∨
        env.convertibleTo (addLvalueRef (addConst Alloc)) a.Allocator)
  onViolation := .illFormed

/-- [coro.generator.promise]/17: with `Allocator = void` and the plain
overload, `A` is `allocator<void>`. -/
theorem allocatorA_plain_void (env : TypeEnv) (a : GeneratorArgs) (Alloc : QualType)
    (h : isExactlyVoid a.Allocator = true) :
    allocatorA env a .plain Alloc = env.stdAllocatorVoid := by
  simp [allocatorA, h, NewOverload.hasAlloc]

/-- [coro.generator.promise]/17: with `Allocator = void` and an `Alloc`
overload, `A` is `Alloc`. -/
theorem allocatorA_alloc_void (env : TypeEnv) (a : GeneratorArgs) (ov : NewOverload)
    (Alloc : QualType) (h : isExactlyVoid a.Allocator = true) (ho : ov.hasAlloc = true) :
    allocatorA env a ov Alloc = Alloc := by
  simp [allocatorA, h, ho]

/-- [coro.generator.promise]/17: a non-`void` `Allocator` always wins. -/
theorem allocatorA_nonvoid (env : TypeEnv) (a : GeneratorArgs) (ov : NewOverload)
    (Alloc : QualType) (h : isExactlyVoid a.Allocator = false) :
    allocatorA env a ov Alloc = a.Allocator := by
  simp [allocatorA, h]

/-! ## Run-time effects -/

/-- Values of the allocator types involved in [coro.generator.promise]/19–22.
Allocator behavior is owned by [allocator.requirements]. -/
structure AllocModel where
  /-- Values of the type of the function argument `alloc`. -/
  ArgAlloc : Type
  /-- Values of type `A`. -/
  AVal : Type
  /-- Values of type `B`. -/
  BVal : Type
  /-- `A(alloc)`. -/
  convert : ArgAlloc → AVal
  /-- `A()`. -/
  default : AVal
  /-- Initialization of a `B` from an `A` (rebinding conversion). -/
  rebind : AVal → BVal
  /-- [allocator.requirements]: `a1 == a2` for allocators of type `B`: each
  can deallocate storage allocated by the other. -/
  eq : BVal → BVal → Bool
  eq_refl : ∀ b, eq b b = true
  /-- [coro.generator.promise]/19: size in bytes of the unspecified additional
  state stored so that `operator delete` can deallocate with an allocator
  equal to `b`. -/
  extraState : BVal → Nat

/-- [coro.generator.promise]/19: the allocator `b` of type `B` is initialized
with `A(alloc)` for the overloads with a function parameter `alloc`, and with
`A()` otherwise. -/
def AllocModel.allocatorFor (M : AllocModel) : Option M.ArgAlloc → M.BVal
  | some alloc => M.rebind (M.convert alloc)
  | none => M.rebind M.default

/-- [coro.generator.promise]/19: the length of the smallest array of `U`
(each element of size `unit`) providing `bytes` bytes. -/
def arrayCount (unit bytes : Nat) : Nat := (bytes + unit - 1) / unit

/-- [coro.generator.promise]/19: the array is sufficient. -/
theorem arrayCount_sufficient (unit bytes : Nat) (h : 0 < unit) :
    bytes ≤ arrayCount unit bytes * unit := by
  unfold arrayCount
  have h1 := Nat.div_add_mod (bytes + unit - 1) unit
  have h2 := Nat.mod_lt (bytes + unit - 1) h
  rw [Nat.mul_comm]
  omega

/-- [coro.generator.promise]/19: the array is the smallest sufficient one. -/
theorem arrayCount_least (unit bytes n : Nat) (h : 0 < unit) (hn : bytes ≤ n * unit) :
    arrayCount unit bytes ≤ n := by
  unfold arrayCount
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
  omega

#guard arrayCount 16 0 = 0
#guard arrayCount 16 1 = 1
#guard arrayCount 16 16 = 1
#guard arrayCount 16 17 = 2
#guard arrayCount 16 100 = 7

/-- A block of storage obtained by `promise_type::operator new`. -/
structure Block (M : AllocModel) where
  /-- Address of the storage ([coro.generator.promise]/20). -/
  ptr : Nat
  /-- The `size` argument of `operator new`. -/
  size : Nat
  /-- Number of `U` elements allocated. -/
  count : Nat
  /-- The allocator `b` used. -/
  alloc : M.BVal

/-- The storage currently allocated through `promise_type::operator new`. -/
structure AllocState (M : AllocModel) where
  blocks : List (Block M)

/-- [coro.generator.promise]/19–20 *Effects*, *Returns*: `operator new(size, ...)`
initializes `b`, uses it to allocate the smallest array of `U` sufficient for
a coroutine state of size `size` plus the additional state, and returns a
pointer `ptr` to the allocated storage. Which address the allocator returns
is not determined here, so this is a relation; the address is distinct from
those of live blocks. -/
def OperatorNew (I : AllocImpl) (M : AllocModel) (s : AllocState M) (size : Nat)
    (alloc : Option M.ArgAlloc) (ptr : Nat) (s' : AllocState M) : Prop :=
  (∀ blk ∈ s.blocks, blk.ptr ≠ ptr) ∧
  s'.blocks =
    { ptr := ptr, size := size,
      count := arrayCount I.defaultNewAlignment (size + M.extraState (M.allocatorFor alloc)),
      alloc := M.allocatorFor alloc } :: s.blocks

/-- [coro.generator.promise]/19: the storage obtained covers the coroutine
state of size `size`. -/
theorem OperatorNew.sufficient {I : AllocImpl} {M : AllocModel} {s s' : AllocState M}
    {size ptr : Nat} {alloc : Option M.ArgAlloc} (h : OperatorNew I M s size alloc ptr s') :
    ∃ blk ∈ s'.blocks, blk.ptr = ptr ∧ size ≤ blk.count * I.defaultNewAlignment := by
  refine ⟨_, by rw [h.2]; exact List.mem_cons_self, rfl, ?_⟩
  exact Nat.le_trans (Nat.le_add_right _ _)
    (arrayCount_sufficient _ _ I.defaultNewAlignment_pos)

/-- What `operator delete` does with the storage: it deallocates `count`
elements of `U` at `ptr` using the allocator `alloc`. -/
structure Deallocation (M : AllocModel) where
  ptr : Nat
  count : Nat
  alloc : M.BVal

/-- [coro.generator.promise]/21–22: `operator delete(pointer, size)`.
*Preconditions*: `pointer` was returned from one of the `operator new`
overloads with a `size` argument equal to `size`; otherwise the result is
`none` (undefined behavior, [structure.specifications]). *Effects*: the
storage is deallocated; the recorded allocator is the one used to allocate
it. -/
def operatorDelete {M : AllocModel} (s : AllocState M) (pointer size : Nat) :
    Option (AllocState M × Deallocation M) :=
  match s.blocks.find? (fun b => b.ptr == pointer) with
  | some blk =>
    if blk.size = size then
      some ({ blocks := s.blocks.filter (fun b => b.ptr != pointer) },
            { ptr := pointer, count := blk.count, alloc := blk.alloc })
    else none
  | none => none

/-- [coro.generator.promise]/22: a deallocation is conforming when it uses an
allocator *equivalent* to the one used to allocate the block. -/
def Deallocation.Conforms {M : AllocModel} (d : Deallocation M) (used : M.BVal) : Prop :=
  M.eq used d.alloc = true

/-- [coro.generator.promise]/21: deleting a pointer that `operator new` did
not return is undefined. -/
theorem operatorDelete_unknown {M : AllocModel} (s : AllocState M) (pointer size : Nat)
    (h : ∀ blk ∈ s.blocks, blk.ptr ≠ pointer) : operatorDelete s pointer size = none := by
  unfold operatorDelete
  have : s.blocks.find? (fun b => b.ptr == pointer) = none := by
    rw [List.find?_eq_none]
    intro b hb
    simpa using h b hb
  rw [this]

/-- [coro.generator.promise]/19–22: storage obtained from `operator new` is
released by `operator delete` with the same `size`, using the allocator `b`
(which is equal to itself), restoring the previous state. -/
theorem operatorDelete_operatorNew {I : AllocImpl} {M : AllocModel} {s s' : AllocState M}
    {size ptr : Nat} {alloc : Option M.ArgAlloc} (h : OperatorNew I M s size alloc ptr s') :
    ∃ d, operatorDelete s' ptr size = some (s, d) ∧ d.Conforms (M.allocatorFor alloc) := by
  obtain ⟨hfresh, hs'⟩ := h
  cases s with
  | mk blocks =>
    cases s' with
    | mk blocks' =>
      simp only at hs' hfresh
      subst hs'
      have hfilter : blocks.filter (fun b => b.ptr != ptr) = blocks := by
        rw [List.filter_eq_self]
        intro b hb
        simpa using hfresh b hb
      refine ⟨⟨ptr, arrayCount I.defaultNewAlignment
        (size + M.extraState (M.allocatorFor alloc)), M.allocatorFor alloc⟩, ?_, M.eq_refl _⟩
      simp [operatorDelete, hfilter]

/-- [coro.generator.promise]/21: a `size` different from the one passed to
`operator new` violates the precondition. -/
theorem operatorDelete_wrong_size {I : AllocImpl} {M : AllocModel} {s s' : AllocState M}
    {size size' ptr : Nat} {alloc : Option M.ArgAlloc} (h : OperatorNew I M s size alloc ptr s')
    (hne : size ≠ size') : operatorDelete s' ptr size' = none := by
  simp [operatorDelete, h.2, hne]

end CppStd.Ranges.Part09
