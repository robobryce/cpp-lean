import CppStd.Memory.Part05.Monotonic

/-!
# [mem.res.pool]: pool resource classes

A pool resource consists of pools serving different block sizes; each pool
manages chunks divided into blocks of uniform size. The model below is one
conforming behaviour of `synchronized_pool_resource` and
`unsynchronized_pool_resource` (which differ only in synchronization): the
draft fixes the dispatch rule, the replenishment rule and the geometric growth
of chunk sizes, and leaves the block sizes and the chunk growth factor to the
implementation.
-/

namespace CppStd.Memory.Part05

/-! ## [mem.res.pool.options]: `pool_options` -/

/-- `struct pool_options` ([mem.res.pool.overview], synopsis): constructor
options for pool resources. -/
structure PoolOptions where
  /-- The maximum number of blocks allocated at once from the upstream
  memory resource to replenish a pool. -/
  max_blocks_per_chunk : Nat := 0
  /-- The largest allocation size required to be fulfilled by the pooling
  mechanism. -/
  largest_required_pool_block : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- *Implementation-defined* limits and defaults of [mem.res.pool.options] and
the configuration left to the implementation. -/
structure PoolImplementation where
  /-- *Implementation-defined* largest supported value to configure the
  maximum number of blocks to replenish a pool. -/
  maxBlocksPerChunkLimit : Nat
  maxBlocksPerChunkLimit_pos : 0 < maxBlocksPerChunkLimit
  /-- *Implementation-defined* largest supported value to configure the
  largest allocation satisfied directly by a pool. -/
  largestPoolBlockLimit : Nat
  largestPoolBlockLimit_pos : 0 < largestPoolBlockLimit
  /-- *Implementation-defined* default configuration of a pool, used when an
  option is zero or above its limit. -/
  defaultMaxBlocksPerChunk : Nat
  defaultLargestPoolBlock : Nat
  default_pos : 0 < defaultMaxBlocksPerChunk ∧ 0 < defaultLargestPoolBlock
  default_le : defaultMaxBlocksPerChunk ≤ maxBlocksPerChunkLimit ∧
    defaultLargestPoolBlock ≤ largestPoolBlockLimit
  /-- The geometric growth of chunk sizes ([mem.res.pool.overview]/1). -/
  growth : GrowthFactor

/-- [mem.res.pool.options]/1: the effective maximum number of blocks per
chunk: zero or a value above the limit is replaced by the limit's default. -/
def PoolOptions.effectiveMaxBlocks (o : PoolOptions) (P : PoolImplementation) : Nat :=
  if o.max_blocks_per_chunk = 0 ∨ P.maxBlocksPerChunkLimit < o.max_blocks_per_chunk then
    P.defaultMaxBlocksPerChunk
  else
    o.max_blocks_per_chunk

theorem PoolOptions.effectiveMaxBlocks_le_limit (o : PoolOptions) (P : PoolImplementation) :
    PoolOptions.effectiveMaxBlocks o P ≤ P.maxBlocksPerChunkLimit := by
  unfold PoolOptions.effectiveMaxBlocks
  split
  · exact P.default_le.1
  · rename_i h; simp only [not_or, Nat.not_lt] at h; exact h.2

/-- [mem.res.pool.options]/1: the effective value is the specified one when
it is neither zero nor above the limit. -/
theorem PoolOptions.effectiveMaxBlocks_eq (o : PoolOptions) (P : PoolImplementation)
    (h1 : o.max_blocks_per_chunk ≠ 0) (h2 : o.max_blocks_per_chunk ≤ P.maxBlocksPerChunkLimit) :
    PoolOptions.effectiveMaxBlocks o P = o.max_blocks_per_chunk := by
  unfold PoolOptions.effectiveMaxBlocks
  rw [ite_eq_right (by simp [h1, Nat.not_lt.mpr h2])]

/-- [mem.res.pool.options]/2: the effective largest required pool block. -/
def PoolOptions.effectiveLargestBlock (o : PoolOptions) (P : PoolImplementation) : Nat :=
  if o.largest_required_pool_block = 0 ∨ P.largestPoolBlockLimit < o.largest_required_pool_block then
    P.defaultLargestPoolBlock
  else
    o.largest_required_pool_block

theorem PoolOptions.effectiveLargestBlock_le_limit (o : PoolOptions) (P : PoolImplementation) :
    PoolOptions.effectiveLargestBlock o P ≤ P.largestPoolBlockLimit := by
  unfold PoolOptions.effectiveLargestBlock
  split
  · exact P.default_le.2
  · rename_i h; simp only [not_or, Nat.not_lt] at h; exact h.2

theorem PoolOptions.effectiveLargestBlock_eq (o : PoolOptions) (P : PoolImplementation)
    (h1 : o.largest_required_pool_block ≠ 0) (h2 : o.largest_required_pool_block ≤ P.largestPoolBlockLimit) :
    PoolOptions.effectiveLargestBlock o P = o.largest_required_pool_block := by
  unfold PoolOptions.effectiveLargestBlock
  rw [ite_eq_right (by simp [h1, Nat.not_lt.mpr h2])]

/-- [mem.res.pool.options]/1-2: the configuration of a pool resource as
actually built: the block sizes of its pools, the maximum number of blocks
per chunk used in each pool (the implementation *may choose to use a smaller
value than specified* and *different values for different pools*) and the
pass-through threshold (the implementation *may choose a pass-through
threshold larger than specified*). -/
structure PoolConfig (maxBlocksPerChunkLimit : Nat) where
  /-- Block sizes of the pools, increasing; each a power of two. -/
  blockSizes : List Nat
  blockSizes_sorted : List.Pairwise (· < ·) blockSizes
  blockSizes_pow : ∀ b ∈ blockSizes, isPowerOfTwo b = true
  /-- Maximum number of blocks per chunk used for each pool. -/
  maxBlocks : Nat → Nat
  maxBlocks_le : ∀ b, maxBlocks b ≤ maxBlocksPerChunkLimit
  /-- Requests larger than the largest block size are fulfilled from the
  upstream allocator ([mem.res.pool.overview]/1). -/
  threshold : Nat
  /-- Blocks per chunk of the first chunk of each pool. -/
  firstChunkBlocks : Nat
  firstChunkBlocks_pos : 0 < firstChunkBlocks

/-! ## Abstract state -/

/-- One pool: blocks of uniform size carved out of chunks. -/
structure Pool where
  /-- Uniform block size. -/
  blockSize : Nat
  /-- Blocks in the next chunk to be obtained; grows geometrically. -/
  nextChunkBlocks : Nat
  /-- The first chunk's block count, restored by `release()`. -/
  firstChunkBlocks : Nat
  /-- Maximum number of blocks per chunk in this pool. -/
  maxBlocks : Nat
  /-- Free block addresses. -/
  free : List Nat
  /-- Chunks obtained from the upstream resource. -/
  chunks : List Block
  /-- Blocks handed out and not yet returned. -/
  inUse : List Block
  deriving Repr, DecidableEq, Inhabited

/-- The state of a pool resource object. -/
structure PoolResourceState where
  /-- The `upstream` argument provided to the constructor. -/
  upstream : Nat
  /-- The pools, in the order of the configuration's block sizes. -/
  pools : List Pool
  /-- Requests above this size are fulfilled directly from the upstream
  allocator. -/
  threshold : Nat
  /-- Blocks larger than any pool's block size, obtained directly from
  the upstream allocator. -/
  largeBlocks : List Block
  /-- The options the resource was configured with. -/
  opts : PoolOptions
  deriving Repr, DecidableEq, Inhabited

/-- A pool serves a request for `bytes` bytes aligned to `alignment` when its
blocks are large enough and its block size is a multiple of the alignment. -/
def Pool.serves (p : Pool) (bytes alignment : Nat) : Bool :=
  decide (bytes ≤ p.blockSize ∧ alignment ≤ p.blockSize)

/-- Dispatch rule ([mem.res.pool.overview]/1): a request goes to the pool
serving the smallest blocks accommodating at least `bytes` bytes. -/
def selectPool : List Pool → Nat → Nat → Option Nat
  | [], _, _ => none
  | p :: rest, bytes, alignment =>
      if p.serves bytes alignment then some 0 else (selectPool rest bytes alignment).map (· + 1)

theorem selectPool_eq_none_iff {pools : List Pool} {bytes alignment : Nat} :
    selectPool pools bytes alignment = none ↔ ∀ p ∈ pools, p.serves bytes alignment = false := by
  induction pools with
  | nil => simp [selectPool]
  | cons p rest ih =>
    by_cases h : p.serves bytes alignment = true
    · simp [selectPool, h]
    · rw [selectPool, ite_eq_right h]
      constructor
      · intro hn
        have hn' : selectPool rest bytes alignment = none := by
          cases hsel : selectPool rest bytes alignment with
          | none => rfl
          | some k => rw [hsel] at hn; simp at hn
        intro a ha
        cases List.mem_cons.mp ha with
        | inl e => rw [e]; exact Bool.eq_false_iff.mpr h
        | inr hm => exact ih.mp hn' a hm
      · intro hall
        have hn' : selectPool rest bytes alignment = none :=
          ih.mpr fun q hq => hall q (List.mem_cons_of_mem _ hq)
        rw [hn']
        rfl

theorem List.mem_of_get? {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l[i]? = some x → x ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, 0, x, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; rw [h]; simp
  | _ :: t, i + 1, x, h => List.mem_cons_of_mem _ (List.mem_of_get? t i x h)

/-- [mem.res.pool.overview]/1: the pool a request is dispatched to serves it,
i.e. its blocks accommodate `bytes` bytes. -/
theorem selectPool_some_serves : ∀ (pools : List Pool) (bytes alignment : Nat) (i : Nat),
    selectPool pools bytes alignment = some i →
    ∃ p, pools[i]? = some p ∧ p.serves bytes alignment = true := by
  intro pools
  induction pools with
  | nil => intro bytes alignment i h; simp [selectPool] at h
  | cons p rest ih =>
    intro bytes alignment i h
    by_cases hs : p.serves bytes alignment = true
    · rw [selectPool, ite_eq_left hs] at h
      cases h
      exact ⟨p, rfl, hs⟩
    · rw [selectPool, ite_eq_right hs] at h
      cases hsel : selectPool rest bytes alignment with
      | none => rw [hsel] at h; simp at h
      | some k =>
        obtain ⟨q, hq, hqs⟩ := ih bytes alignment k hsel
        rw [hsel] at h
        simp only [Option.map_some] at h
        cases h
        exact ⟨q, by simp [hq], hqs⟩

/-- Requests exceeding the largest block size of any pool are fulfilled
directly from the upstream allocator ([mem.res.pool.overview]/1). -/
theorem selectPool_none_of_large {pools : List Pool} (hp : ∀ p ∈ pools, p.blockSize < bytes) :
    selectPool pools bytes alignment = none :=
  selectPool_eq_none_iff.mpr fun p hp' =>
    decide_eq_false (fun h => absurd h.1 (Nat.not_le.mpr (hp p hp')))

/-! ## [mem.res.pool.ctor]: constructors -/

variable (P : PoolImplementation)

/-- [mem.res.pool.ctor]/1-3: `synchronized_pool_resource(opts, upstream)`.
*Expects*: `upstream` is the address of a valid memory resource. *Effects*:
constructs a pool resource that obtains memory from `upstream` whenever it
cannot satisfy a request from its own pools; it holds a copy of `upstream`
but does not own the resource; the pooling behaviour is tuned by `opts`. -/
def PoolResourceState.build (cfg : PoolConfig P.maxBlocksPerChunkLimit) (opts : PoolOptions) (upstream : Nat) :
    PoolResourceState :=
  let eff := opts.effectiveMaxBlocks P
  { upstream := upstream
    pools := cfg.blockSizes.map fun b =>
      { blockSize := b, nextChunkBlocks := min (cfg.maxBlocks b) cfg.firstChunkBlocks,
        firstChunkBlocks := min (cfg.maxBlocks b) cfg.firstChunkBlocks,
        maxBlocks := min eff (cfg.maxBlocks b), free := [], chunks := [], inUse := [] }
    threshold := max (opts.effectiveLargestBlock P)
      (cfg.blockSizes.foldl max 0)
    largeBlocks := [], opts := opts }

/-- [mem.res.pool.ctor]/2: the constructor holds a copy of `upstream` and does
not own the resource. -/
theorem PoolResourceState.mk_upstream (cfg : PoolConfig P.maxBlocksPerChunkLimit) (opts : PoolOptions) (upstream : Nat) :
    (PoolResourceState.build P cfg opts upstream).upstream = upstream := rfl

/-! ## [mem.res.pool.mem]: members -/

variable {W : Type} (ops : ResourceOps W)

/-- Replenish a pool ([mem.res.pool.overview]/1): obtain a chunk of
`min maxBlocks nextChunkBlocks` blocks from the upstream resource and grow
the next chunk geometrically. -/
def Pool.replenish (upstream : Nat) (p : Pool) (w : W) : Except Exception (Nat × Pool × W) :=
  let nb := min p.maxBlocks p.nextChunkBlocks
  match ops.allocate upstream (nb * p.blockSize) p.blockSize w with
  | Except.error e => Except.error e
  | Except.ok (chunk, w') =>
    Except.ok (chunk.addr,
      { p with
free := (List.range nb).map (fun k => chunk.addr + k * p.blockSize) ++ p.free,
        chunks := chunk :: p.chunks,
        nextChunkBlocks := min p.maxBlocks (P.growth.grow p.nextChunkBlocks) }, w')

/-- Replace the pool at index `i`. -/
def updatePool (pools : List Pool) (i : Nat) (f : Pool → Pool) : List Pool :=
  pools.mapIdx fun j p => if j = i then f p else p

/-- [mem.res.pool.mem]/4-6: `do_allocate(bytes, alignment)`: if the pool
selected for `bytes` can satisfy the request from its own free blocks, a
block is taken from it; otherwise the pool is replenished from
`upstream_resource()->allocate()`; a request larger than any pool's blocks is
allocated directly from `upstream_resource()->allocate()`. -/
def PoolResource.doAllocate (s : PoolResourceState) (bytes alignment : Nat)
    (w : W) : Throws (Block × PoolResourceState × W) :=
  match selectPool s.pools bytes alignment with
  | none =>
      match ops.allocate s.upstream bytes alignment w with
      | Except.error e => Except.error e
      | Except.ok (blk, w') =>
        Except.ok (blk, { s with
largeBlocks := blk :: s.largeBlocks }, w')
  | some i =>
      match s.pools[i]? with
      | none => Except.error (Exception.arbitrary 0)  -- unreachable: the index comes from the pool list
      | some p =>
        match p.free with
        | addr :: rest =>
            let blk : Block := Block.mk addr bytes alignment
            Except.ok (blk,
              { s with
pools := updatePool s.pools i
                (fun p => { p with
free := rest, inUse := blk :: p.inUse }) }, w)
        | [] =>
          match p.replenish P ops s.upstream w with
          | Except.error e => Except.error e
          | Except.ok (addr, p', w') =>
            -- the replenished chunk's first block (address `addr`) is handed
            -- out, so it is not kept in the free list
            let blk : Block := Block.mk addr bytes alignment
            Except.ok (blk,
              { s with
pools := updatePool s.pools i
                (fun _ => { p' with free := p'.free.drop 1, inUse := blk :: p'.inUse }) }, w')

/-- [mem.res.pool.mem]/7-9: `do_deallocate(p, bytes, alignment)` returns the
memory at `p` to the pool; whether this results in a call to
`upstream_resource()->deallocate()` is unspecified (this behaviour never
calls it for pool blocks and always calls it for blocks obtained directly
from the upstream allocator). Throws nothing. -/
def PoolResource.doDeallocate (s : PoolResourceState) (p bytes alignment : Nat)
    (w : W) : PoolResourceState × W :=
  let blk : Block := Block.mk p bytes alignment
  match selectPool s.pools bytes alignment with
  | none =>
      if blk ∈ s.largeBlocks then
        ({ s with
largeBlocks := s.largeBlocks.erase blk },
          ops.deallocate s.upstream p bytes alignment w)
      else (s, w)
  | some i =>
      ({ s with
pools := updatePool s.pools i
        (fun q => { q with
free := p :: q.free, inUse := q.inUse.erase blk }) }, w)

/-- [mem.res.pool.mem]/10: `do_is_equal(other)` returns `this == &other`. -/
def PoolResource.doIsEqual (this : Nat) (_s : PoolResourceState) (other : Nat) : Bool :=
  this == other

/-- Blocks handed out by the resource. -/
def PoolResource.provides (s : PoolResourceState) (blk : Block) : Prop :=
  blk ∈ s.largeBlocks ∨ ∃ p ∈ s.pools, blk ∈ p.inUse

/-- The resource can dispose of a block if it was obtained directly from the
upstream resource or if it is a block in use in a pool whose block size
covers it ([mem.res.class.public]/3: `p` was returned by `allocate` on this
object and has not been deallocated). -/
def PoolResource.accepts (s : PoolResourceState) (blk : Block) : Prop :=
  blk ∈ s.largeBlocks ∨ ∃ p ∈ s.pools, blk ∈ p.inUse ∧ blk.size ≤ p.blockSize


/-- [mem.res.pool.mem]/1-2: `release()` calls `upstream_resource()->deallocate()`
as necessary to release all allocated memory, even if `deallocate` has not
been called for some blocks. -/
def PoolResource.release (s : PoolResourceState) (w : W) : PoolResourceState × W :=
  let w1 := s.pools.foldl (fun w p =>
    p.chunks.foldl (fun w c => ops.deallocate s.upstream c.addr c.size c.alignment w) w) w
  let w2 := s.largeBlocks.foldl (fun w b => ops.deallocate s.upstream b.addr b.size b.alignment w) w1
  ({ s with
    pools := s.pools.map fun p => { p with
free := [], chunks := [], inUse := [],
      nextChunkBlocks := p.firstChunkBlocks },
    largeBlocks := [] }, w2)

/-- [mem.res.pool.mem]/3: `upstream_resource()` returns the value of the
`upstream` argument provided to the constructor. -/
def PoolResource.upstream_resource (s : PoolResourceState) : Nat := s.upstream

/-- [mem.res.pool.mem]/4: `options()` returns the options that control the
pooling behaviour: zero values are replaced by defaults and sizes may be
rounded. -/
def PoolResource.options (s : PoolResourceState) (P : PoolImplementation) : PoolOptions :=
  { max_blocks_per_chunk := s.opts.effectiveMaxBlocks P,
    largest_required_pool_block := s.opts.effectiveLargestBlock P }

/-- [mem.res.pool.ctor]/4 and the synopsis: the destructor calls `release()`. -/
def PoolResource.destroy (s : PoolResourceState) (w : W) : PoolResourceState × W :=
  PoolResource.release ops s w

/-! ## Properties -/

/-- [mem.res.mem.pool]/2: after `release()` no memory is held. -/
theorem PoolResource.release_effects (s : PoolResourceState) (w : W) :
    (PoolResource.release ops s w).1.largeBlocks = [] ∧
      ∀ p ∈ (PoolResource.release ops s w).1.pools,
        p.free = [] ∧ p.chunks = [] ∧ p.inUse = [] ∧ p.nextChunkBlocks = p.firstChunkBlocks := by
  simp [PoolResource.release]

/-- [mem.res.pool.mem]/7-9: `do_deallocate` throws nothing (its result is a
plain state). -/
theorem PoolResource.doDeallocate_throwsNothing (s : PoolResourceState) (p bytes alignment : Nat)
    (w : W) : ∃ s' w', PoolResource.doDeallocate ops s p bytes alignment w = (s', w') :=
  ⟨_, _, rfl⟩

/-- [mem.res.pool.overview]/1: a request that exceeds every pool's block size
is fulfilled directly from the upstream allocator. -/
theorem PoolResource.doAllocate_large (s : PoolResourceState) (bytes alignment : Nat) (w : W)
    (h : ∀ p ∈ s.pools, p.blockSize < bytes)
    (ha : ops.allocate s.upstream bytes alignment w = Except.ok (blk, w')) :
    PoolResource.doAllocate P ops s bytes alignment w =
      Except.ok (blk, { s with
largeBlocks := blk :: s.largeBlocks }, w') := by
  simp only [PoolResource.doAllocate, selectPool_none_of_large h, ha]

/-- [mem.res.pool.overview]/1: a request served by a pool with free blocks is
satisfied from the pool's own data structures without calling the upstream
allocator. -/
theorem PoolResource.doAllocate_free (s : PoolResourceState) (i : Nat) (p : Pool)
    (bytes alignment : Nat) (w : W) (addr : Nat) (rest : List Nat)
    (hsel : selectPool s.pools bytes alignment = some i)
    (hp : s.pools[i]? = some p) (hfree : p.free = addr :: rest) :
    PoolResource.doAllocate P ops s bytes alignment w =
      Except.ok (Block.mk addr bytes alignment,
        { s with
pools := updatePool s.pools i
          (fun q => { q with
free := rest, inUse := Block.mk addr bytes alignment :: q.inUse }) }, w) := by
  simp only [PoolResource.doAllocate, hsel, hp, hfree]

/-- Invariant of a pool resource: every free block address of a pool is
aligned to the pool's block size (true initially, and preserved by
replenishment from a conforming upstream resource and by `do_deallocate`
returning a block to its pool). -/
def PoolWellFormed (s : PoolResourceState) : Prop :=
  ∀ p ∈ s.pools, ∀ a ∈ p.free, IsAligned a p.blockSize

/-- [mem.res.private]/3: a block served from the free list of a pool is
aligned to `alignment` and large enough. -/
theorem PoolResource.doAllocate_free_returns {s : PoolResourceState} {i : Nat} {p : Pool}
    {bytes alignment : Nat} {addr : Nat} {rest : List Nat}
    (hw : PoolWellFormed s) (hp2 : isPowerOfTwo alignment = true)
    (hsel : selectPool s.pools bytes alignment = some i)
    (hp : s.pools[i]? = some p) (hfree : p.free = addr :: rest)
    (hpb : isPowerOfTwo p.blockSize = true) :
    Satisfies (Block.mk addr bytes alignment) bytes alignment := by
  obtain ⟨q, hq, hqs⟩ := selectPool_some_serves s.pools bytes alignment i hsel
  rw [hp] at hq
  cases hq
  have hm : p ∈ s.pools := List.mem_of_get? _ _ _ hp
  have ha : addr ∈ p.free := by rw [hfree]; simp
  have hal := hw p hm addr ha
  simp only [Pool.serves, decide_eq_true_eq] at hqs
  exact ⟨Nat.le_refl _, rfl, Nat.ne_of_gt (isPowerOfTwo_pos hp2), IsAligned.of_le hal hpb hp2 hqs.2⟩

/-- [mem.res.pool.mem]/4-6: the returned storage meets the requirements for a
class derived from `memory_resource`: for a block served from a pool's free
list this is `doAllocate_free_returns`. -/
theorem PoolResource.doAllocate_free_satisfies {s : PoolResourceState} {i : Nat} {p : Pool}
    {bytes alignment : Nat} {addr : Nat} {rest : List Nat} {w : W}
    (hw : PoolWellFormed s) (hp2 : isPowerOfTwo alignment = true)
    (hsel : selectPool s.pools bytes alignment = some i)
    (hp : s.pools[i]? = some p) (hfree : p.free = addr :: rest)
    (hpb : isPowerOfTwo p.blockSize = true)
    (blk : Block) (s' : PoolResourceState) (w' : W)
    (h : PoolResource.doAllocate P ops s bytes alignment w = Except.ok (blk, s', w')) :
    Satisfies blk bytes alignment := by
  rw [PoolResource.doAllocate_free P ops s i p bytes alignment w addr rest hsel hp hfree] at h
  cases h
  exact PoolResource.doAllocate_free_returns hw hp2 hsel hp hfree hpb
/-- [mem.res.pool.mem]/4-6: a block served from a pool's free list is accepted
by the resulting state: it is in use in that pool and fits its block size. -/
theorem PoolResource.doAllocate_free_accepts (s : PoolResourceState) (i : Nat) (p : Pool)
    (bytes alignment : Nat) (w : W) (addr : Nat) (rest : List Nat)
    (hsel : selectPool s.pools bytes alignment = some i)
    (hp : s.pools[i]? = some p) (hfree : p.free = addr :: rest)
    (s' : PoolResourceState) (w' : W)
    (h : PoolResource.doAllocate P ops s bytes alignment w = Except.ok (Block.mk addr bytes alignment, s', w')) :
    PoolResource.accepts s' (Block.mk addr bytes alignment) := by
  obtain ⟨q, hq, hqs⟩ := selectPool_some_serves s.pools bytes alignment i hsel
  rw [hp] at hq
  cases hq
  simp only [Pool.serves, decide_eq_true_eq] at hqs
  rw [PoolResource.doAllocate_free P ops s i p bytes alignment w addr rest hsel hp hfree] at h
  cases h
  obtain ⟨hi, hpidx⟩ := List.getElem?_eq_some_iff.mp hp
  refine Or.inr ⟨{ p with free := rest, inUse := Block.mk addr bytes alignment :: p.inUse }, ?_,
    List.mem_cons_self .., hqs.1⟩
  · exact List.mem_mapIdx.mpr ⟨i, hi, by simp [hpidx]⟩


/-- `synchronized_pool_resource` and `unsynchronized_pool_resource` as classes
derived from `memory_resource`; they differ only in synchronization
([mem.res.pool.overview]/2), which is not observable in a sequential world. -/
def poolResourceClass (P : PoolImplementation) (W : Type) : MemoryResourceClass W where
  State := PoolResourceState
  doAllocate ops w _this s bytes alignment := PoolResource.doAllocate P ops s bytes alignment w
  doDeallocate ops w _this s p bytes alignment := PoolResource.doDeallocate ops s p bytes alignment w
  doIsEqual := PoolResource.doIsEqual
  provides := PoolResource.provides
  accepts := PoolResource.accepts

end CppStd.Memory.Part05
