import CppStd.Memory.Part05.PolymorphicAllocator
import CppStd.Memory.Part05.Global
import CppStd.Memory.Part05.Pool
import CppStd.Memory.Part05.ScopedAdaptor

/-!
# Executable checks of [mem.res] against a bump-allocator world

The world is the next free address; its single resource allocates by bumping
that address. The checks below evaluate the specifications of this unit on
that world.
-/

namespace CppStd.Memory.Part05

theorem le_two_pow (a : Nat) : a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : Nat) ≤ 2 ^ n := Nat.two_pow_pos n
    have h3 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    omega

/-- A world: the next free address. -/
abbrev BumpWorld := Nat

/-- `memory_resource` operations in the bump world: allocation returns the
aligned current address and advances it; deallocation does nothing; resources
are identified by their addresses. -/
def bumpOps : ResourceOps BumpWorld where
  allocate _ bytes alignment w :=
    Except.ok (Block.mk (alignUp w alignment) bytes alignment, alignUp w alignment + bytes)
  deallocate _ _ _ _ w := w
  isEqual a b _ := a == b
  getDefault _ := 1
  setDefault _ w := (1, w)

/-- The bump resource conforms: every allocation has the requested size and
alignment (given a positive alignment). -/
theorem bumpOps_conforms : UpstreamConforms bumpOps := by
  intro r bytes alignment w blk w' _ h
  simp only [bumpOps] at h
  cases h
  refine ⟨Nat.le_refl _, rfl, Nat.ne_of_gt (isPowerOfTwo_pos ‹_›), alignUp_aligned _⟩

/-- Implementation choices for the examples. -/
def exampleMonotonic : MonotonicImplementation where
  defaultNextBufferSize := 16
  defaultNextBufferSize_pos := by omega
  growth := ⟨2, 1, by omega, by omega⟩
  chooseInitialSize := fun n => n
  chooseInitialSize_ge := fun n => Nat.le_refl n
  chooseUpstreamAlignment := fun a => 2 ^ a
  chooseUpstreamAlignment_ge := le_two_pow
  chooseUpstreamAlignment_pow := fun a => (isPowerOfTwo_iff (2 ^ a)).mpr ⟨a, rfl⟩

/-- [mem.res.monotonic.buffer.mem]/4: a first allocation replenishes the
buffer from the upstream resource. -/
example : MonotonicBuffer.doAllocate exampleMonotonic bumpOps
    (MonotonicBufferState.mkWithSize exampleMonotonic 16 1) 10 8 0 =
  Except.ok (Block.mk 0 10 8,
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 0 16 10), next_buffer_size := 32,
      owned := [Block.mk 0 16 256], live := [Block.mk 0 10 8], initial := (none, 16) }, 16) := by decide

/-- [mem.res.monotonic.buffer.mem]/4: a request that does not fit in the
current buffer's unused space obtains a new, larger buffer. -/
example : MonotonicBuffer.doAllocate exampleMonotonic bumpOps
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 0 16 10), next_buffer_size := 32,
      owned := [Block.mk 0 16 256], live := [Block.mk 0 10 8], initial := (none, 16) } 4 8 16 =
  Except.ok (Block.mk 256 4 8,
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 256 32 4), next_buffer_size := 64,
      owned := [Block.mk 256 32 256, Block.mk 0 16 256],
      live := [Block.mk 256 4 8, Block.mk 0 10 8], initial := (none, 16) }, 288) := by decide

/-- [mem.res.monotonic.buffer.mem]/4: a request that fits in the unused space
of the current buffer is satisfied there without a new buffer. -/
example : MonotonicBuffer.doAllocate exampleMonotonic bumpOps
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 256 32 4), next_buffer_size := 64,
      owned := [Block.mk 256 32 256, Block.mk 0 16 256], live := [Block.mk 256 4 8, Block.mk 0 10 8],
      initial := (none, 16) } 12 8 288 =
  Except.ok (Block.mk 264 12 8,
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 256 32 20), next_buffer_size := 64,
      owned := [Block.mk 256 32 256, Block.mk 0 16 256],
      live := [Block.mk 264 12 8, Block.mk 256 4 8, Block.mk 0 10 8], initial := (none, 16) }, 288) := by decide

/-- [mem.res.monotonic.buffer.mem]/6-8: `do_deallocate` has no effect. -/
example : MonotonicBuffer.doDeallocate (MonotonicBufferState.mkWithSize exampleMonotonic 16 1) 0 10 8 16 =
  (MonotonicBufferState.mkWithSize exampleMonotonic 16 1, 16) := by decide

/-- [mem.res.monotonic.buffer.mem]/1-2: `release()` releases every buffer
obtained from the upstream resource and restores the initial configuration. -/
example : (MonotonicBuffer.release bumpOps
    { upstream_rsrc := 1, current_buffer := some (Buffer.mk 16 32 4), next_buffer_size := 64,
      owned := [Block.mk 256 32 256, Block.mk 0 16 256], live := [], initial := (none, 16) } 288).1 =
  { upstream_rsrc := 1, current_buffer := none, next_buffer_size := 16, owned := [], live := [],
    initial := (none, 16) } := by decide

/-- [mem.res.monotonic.buffer.ctor]/4: with a caller-supplied buffer the
current buffer is that buffer and the next buffer size is grown. -/
example : (MonotonicBufferState.mkWithBuffer exampleMonotonic 5 7 1).current_buffer =
    some (Buffer.mk 5 7 0) ∧
  (MonotonicBufferState.mkWithBuffer exampleMonotonic 5 7 1).next_buffer_size = 14 := by decide

/-- [mem.res.monotonic.buffer.mem]/5: the monotonic buffer resource answers
`is_equal` only for its own address. -/
example : MonotonicBuffer.doIsEqual 3 (MonotonicBufferState.mkWithUpstream exampleMonotonic 1) 3 = true ∧
  MonotonicBuffer.doIsEqual 3 (MonotonicBufferState.mkWithUpstream exampleMonotonic 1) 4 = false := by decide

/-- Type layout for the `polymorphic_allocator` checks: `size_t` has maximum
value 100, `int` has size and alignment 4. -/
def exampleLayout : TypeLayout where
  sizeTMax := 100
  sizeof := fun _ => 4
  alignof := fun _ => 4
  sizeTMax_pos := by omega
  sizeof_pos := fun _ => by omega
  alignof_powerOfTwo := fun _ => (isPowerOfTwo_iff 4).mpr ⟨2, rfl⟩

/-- [mem.poly.allocator.mem]/1: `allocate(n)` allocates `n * sizeof(Tp)` bytes
aligned to `alignof(Tp)` from the resource. -/
example : PolymorphicAllocator.allocate bumpOps exampleLayout (CppType.fundamental .int) ⟨1⟩ 3 0 =
  Except.ok (Block.mk 0 12 4, 12) := by decide

/-- [mem.poly.allocator.mem]/1: `allocate(n)` throws `bad_array_new_length`
when `numeric_limits<size_t>::max() / sizeof(Tp) < n`. -/
example : PolymorphicAllocator.allocate bumpOps exampleLayout (CppType.fundamental .int) ⟨1⟩ 26 0 =
  Except.error .badArrayNewLength := by decide

/-- [mem.poly.allocator.mem]/9-12: `allocate_object<T>(n)` allocates
`n * sizeof(T)` bytes and `deallocate_object` frees them. -/
example : PolymorphicAllocator.allocateObject bumpOps exampleLayout (CppType.fundamental .int) (⟨1⟩ : PolymorphicAllocator (CppType.fundamental .int)) 2 0 =
  Except.ok (Block.mk 0 8 4, 8) := by decide

/-- Core-language operations for `new_object`: the constructor throws for
argument 0 and succeeds otherwise; destruction does nothing. -/
def exampleObjects : ObjectOperations BumpWorld where
  construct _ _ _ args w :=
    match args with
    | [0] => Except.error (.arbitrary 1)
    | _ => Except.ok (w + 1)
  destroy _ _ w := w

/-- [mem.poly.allocator.mem]/14-16: `new_object` returns the constructed
object's address. -/
example : PolymorphicAllocator.newObject bumpOps exampleLayout exampleObjects (CppType.fundamental .int) ⟨1⟩ [7] 0 =
  Except.ok (0, 5) := by decide

/-- [mem.poly.allocator.mem]/14-16: if the constructor throws, the storage is
deallocated and the exception is rethrown. -/
example : PolymorphicAllocator.newObject bumpOps exampleLayout exampleObjects (CppType.fundamental .int) ⟨1⟩ [0] 0 =
  Except.error (.arbitrary 1) := by decide

/-- [mem.poly.allocator.ctor]/1: the default constructor uses
`get_default_resource()`. -/
example : (PolymorphicAllocator.mkDefault bumpOps (CppType.fundamental .int) 0).memory_rsrc = 1 := by decide

/-- [mem.poly.allocator.eq]/1: equality of `polymorphic_allocator`s is
equality of their resources. -/
example : PolymorphicAllocator.operatorEq bumpOps (⟨1⟩ : PolymorphicAllocator (CppType.fundamental .int)) (⟨1⟩ : PolymorphicAllocator (CppType.fundamental .int)) 0 = true ∧
  PolymorphicAllocator.operatorEq bumpOps (⟨1⟩ : PolymorphicAllocator (CppType.fundamental .int)) (⟨2⟩ : PolymorphicAllocator (CppType.fundamental .int)) 0 = false := by decide

/-- [mem.res.global]/4-6: `set_default_resource` followed by
`get_default_resource`. -/
example : ((DefaultResourceState.initial 7).set 9).2.get = 9 ∧
  ((DefaultResourceState.initial 7).set 0).2.get = 7 ∧
  ((DefaultResourceState.initial 7).set 9).1 = 7 := by decide

/-- Implementation choices for the pool example. -/
def examplePoolImpl : PoolImplementation where
  maxBlocksPerChunkLimit := 8
  maxBlocksPerChunkLimit_pos := by omega
  largestPoolBlockLimit := 1024
  largestPoolBlockLimit_pos := by omega
  defaultMaxBlocksPerChunk := 4
  defaultLargestPoolBlock := 512
  default_pos := by omega
  default_le := by omega
  growth := ⟨2, 1, by omega, by omega⟩

/-- Pool configuration: blocks of 16 and 64 bytes, at most 4 blocks per chunk. -/
def examplePoolConfig : PoolConfig examplePoolImpl.maxBlocksPerChunkLimit where
  blockSizes := [16, 64]
  blockSizes_sorted := by decide
  blockSizes_pow := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact (isPowerOfTwo_iff 16).mpr ⟨4, rfl⟩
    · exact (isPowerOfTwo_iff 64).mpr ⟨6, rfl⟩
  maxBlocks := fun _ => 4
  maxBlocks_le := fun _ => by decide
  threshold := 64
  firstChunkBlocks := 2
  firstChunkBlocks_pos := by omega

/-- [mem.res.pool.overview]/1: a request of 20 bytes goes to the pool serving
64-byte blocks, which is replenished with a chunk of 2 blocks; the first
block is returned. -/
example : PoolResource.doAllocate examplePoolImpl bumpOps
    (PoolResourceState.build examplePoolImpl examplePoolConfig ({} : PoolOptions) 1) 20 8 0 =
  Except.ok (Block.mk 0 20 8,
    { upstream := 1, pools :=
      [ { blockSize := 16, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] },
        { blockSize := 64, nextChunkBlocks := 4, firstChunkBlocks := 2, maxBlocks := 4,
          free := [64], chunks := [Block.mk 0 128 64], inUse := [Block.mk 0 20 8] } ],
      threshold := 512, largeBlocks := [], opts := {} }, 128) := by decide

/-- [mem.res.pool.overview]/1: the next request of 20 bytes is served from the
pool's free block without calling the upstream allocator. -/
example : PoolResource.doAllocate examplePoolImpl bumpOps
    { upstream := 1, pools :=
      [ { blockSize := 16, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] },
        { blockSize := 64, nextChunkBlocks := 4, firstChunkBlocks := 2, maxBlocks := 4,
          free := [64], chunks := [Block.mk 0 128 64], inUse := [Block.mk 0 20 8] } ],
      threshold := 512, largeBlocks := [], opts := {} } 20 8 128 =
  Except.ok (Block.mk 64 20 8,
    { upstream := 1, pools :=
      [ { blockSize := 16, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] },
        { blockSize := 64, nextChunkBlocks := 4, firstChunkBlocks := 2, maxBlocks := 4,
          free := [], chunks := [Block.mk 0 128 64], inUse := [Block.mk 64 20 8, Block.mk 0 20 8] } ],
      threshold := 512, largeBlocks := [], opts := {} }, 128) := by decide

/-- [mem.res.pool.overview]/1: a request exceeding every pool's block size is
fulfilled directly from the upstream allocator. -/
example : PoolResource.doAllocate examplePoolImpl bumpOps
    (PoolResourceState.build examplePoolImpl examplePoolConfig ({} : PoolOptions) 1) 100 8 0 =
  Except.ok (Block.mk 0 100 8,
    { upstream := 1, pools :=
      [ { blockSize := 16, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] },
        { blockSize := 64, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] } ],
      threshold := 512, largeBlocks := [Block.mk 0 100 8], opts := {} }, 100) := by decide

/-- [mem.res.pool.mem]/7-9: `do_deallocate` returns a block to its pool. -/
example : (PoolResource.doDeallocate bumpOps
    { upstream := 1, pools :=
      [ { blockSize := 16, nextChunkBlocks := 2, firstChunkBlocks := 2, maxBlocks := 4, free := [],
          chunks := [], inUse := [] },
        { blockSize := 64, nextChunkBlocks := 4, firstChunkBlocks := 2, maxBlocks := 4,
          free := [], chunks := [], inUse := [Block.mk 64 20 8] } ],
      threshold := 512, largeBlocks := [], opts := {} } 0 20 8 128).1.pools[1]!.free = [0] := by decide

/-- [mem.res.pool.options]/1-2: zero or out-of-range options are replaced by
the implementation-defined defaults. -/
example : PoolOptions.effectiveMaxBlocks {} examplePoolImpl = 4 ∧
  PoolOptions.effectiveMaxBlocks { max_blocks_per_chunk := 3 } examplePoolImpl = 3 ∧
  PoolOptions.effectiveLargestBlock { largest_required_pool_block := 2000 } examplePoolImpl = 512 := by decide

/-- [allocator.adaptor.members]/1: `OUTERMOST` of an adaptor whose outer
allocator is itself an adaptor is the outermost (plain) allocator. -/
example : (AllocNode.adaptorNoInner (AllocNode.adaptorNoInner (AllocNode.leaf (Inhabited.default : AllocatorTraits BumpWorld)))).outermost =
    AllocNode.leaf (Inhabited.default : AllocatorTraits BumpWorld) := rfl

/-- [allocator.adaptor.types]/2, /5: flags are the disjunction resp.
conjunction of the flags of the outer and inner allocators. -/
def leafWith (p : Bool) (e : Bool) : AllocNode BumpWorld :=
  .leaf { (Inhabited.default : AllocatorTraits BumpWorld) with propagateCopy := p, isAlwaysEqual := e }

example : (AllocNode.traits (fun _ a => a) (AllocNode.adaptor (leafWith true false) (leafWith false false))).propagateCopy = true ∧
  (AllocNode.traits (fun _ a => a) (AllocNode.adaptor (leafWith true false) (leafWith false false))).isAlwaysEqual = false ∧
  (AllocNode.traits (fun _ a => a) (AllocNode.adaptorNoInner (leafWith false true))).isAlwaysEqual = true := by decide

/-- [scoped.adaptor.operators]/1: adaptors with equal allocators compare
equal, and different outer allocators compare unequal. -/
def trait (n : Nat) : AllocatorTraits BumpWorld :=
  { (Inhabited.default : AllocatorTraits BumpWorld) with id := n, isAlwaysEqual := true }

example : ScopedAdaptor.operatorEq
    (⟨.adaptorNoInner (AllocNode.leaf (trait 1)), [trait 1]⟩ : ScopedAdaptor BumpWorld)
    ⟨.adaptorNoInner (AllocNode.leaf (trait 1)), [trait 1]⟩ = true ∧
  ScopedAdaptor.operatorEq
    (⟨.adaptorNoInner (AllocNode.leaf (trait 1)), [trait 1]⟩ : ScopedAdaptor BumpWorld)
    ⟨.adaptorNoInner (AllocNode.leaf (trait 2)), [trait 2]⟩ = false := by decide

end CppStd.Memory.Part05
