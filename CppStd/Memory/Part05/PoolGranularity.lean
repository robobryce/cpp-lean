import CppStd.Memory.Part05.Pool

/-!
# [mem.res.pool.mem]/4: the rounding done by `options()`

The options returned by `pool_options options() const` may differ from those
supplied to the constructor: zero values are replaced by the
implementation-defined defaults ([mem.res.pool.options]) and *sizes may be
rounded to unspecified granularity*. `Pool.lean` returns the effective values;
this file models the rounding as an implementation parameter.
-/

namespace CppStd.Memory.Part05

/-- [mem.res.pool.mem]/4: rounding of a size to a granularity `g`: the result
is a multiple of `g` within one step of the original (in either direction),
and a positive size is never rounded to zero. -/
structure Rounding where
  /-- Round `n` to the granularity `g`. -/
  round : Nat → Nat → Nat
  /-- The result is a multiple of the granularity. -/
  round_multiple : ∀ g n, ∃ k, round g n = k * g
  /-- The result is within one step below or above the original. -/
  round_close : ∀ g n, round g n < n + g ∧ n < round g n + g
  /-- A positive size stays positive. -/
  round_pos : ∀ g n, 0 < n → 0 < round g n

/-- The unspecified granularity to which `synchronized_pool_resource::options()`
and `unsynchronized_pool_resource::options()` round the two sizes. -/
structure PoolGranularity where
  /-- Granularity of `max_blocks_per_chunk`. -/
  maxBlocksStep : Nat
  /-- Granularity of `largest_required_pool_block`. -/
  largestBlockStep : Nat
  maxBlocksStep_pos : 0 < maxBlocksStep
  largestBlockStep_pos : 0 < largestBlockStep

/-- [mem.res.pool.mem]/4: a size that is already a multiple of the granularity
is returned unchanged by rounding. -/
theorem Rounding.round_of_multiple {R : Rounding} {g n : Nat} (h : ∃ m, n = m * g) : R.round g n = n := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨k, hk⟩ := R.round_multiple g n
  obtain ⟨h1, h2⟩ := R.round_close g n
  rw [hk, hm] at h1 h2
  have hkm : k ≤ m := Nat.le_of_not_lt fun hlt => by
    have hle : (m + 1) * g ≤ k * g := Nat.mul_le_mul_right g (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hmk : m ≤ k := Nat.le_of_not_lt fun hlt => by
    have hle : (k + 1) * g ≤ m * g := Nat.mul_le_mul_right g (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  rw [Nat.le_antisymm hkm hmk] at hk
  rw [hk, hm]

/-- [mem.res.pool.mem]/4: `options()` returns the effective configuration of the
resource ([mem.res.pool.options]: zero or out-of-range values replaced by the
implementation-defined defaults) rounded to the implementation's granularity. -/
def PoolResource.optionsRounded (R : Rounding) (G : PoolGranularity) (s : PoolResourceState)
    (P : PoolImplementation) : PoolOptions :=
  { max_blocks_per_chunk := R.round G.maxBlocksStep (s.opts.effectiveMaxBlocks P),
    largest_required_pool_block := R.round G.largestBlockStep (s.opts.effectiveLargestBlock P) }

/-- [mem.res.pool.mem]/4: the reported sizes are multiples of the granularity. -/
theorem PoolResource.optionsRounded_multiples (R : Rounding) (G : PoolGranularity)
    (s : PoolResourceState) (P : PoolImplementation) :
    (∃ k, (PoolResource.optionsRounded R G s P).max_blocks_per_chunk = k * G.maxBlocksStep) ∧
      ∃ k, (PoolResource.optionsRounded R G s P).largest_required_pool_block = k * G.largestBlockStep :=
  ⟨R.round_multiple _ _, R.round_multiple _ _⟩

/-- [mem.res.pool.mem]/4: the reported sizes differ from the effective ones by
less than the granularity. -/
theorem PoolResource.optionsRounded_close (R : Rounding) (G : PoolGranularity)
    (s : PoolResourceState) (P : PoolImplementation) :
    (PoolResource.optionsRounded R G s P).max_blocks_per_chunk <
        s.opts.effectiveMaxBlocks P + G.maxBlocksStep ∧
      s.opts.effectiveMaxBlocks P <
        (PoolResource.optionsRounded R G s P).max_blocks_per_chunk + G.maxBlocksStep ∧
      (PoolResource.optionsRounded R G s P).largest_required_pool_block <
        s.opts.effectiveLargestBlock P + G.largestBlockStep ∧
      s.opts.effectiveLargestBlock P <
        (PoolResource.optionsRounded R G s P).largest_required_pool_block + G.largestBlockStep :=
  ⟨(R.round_close _ _).1, (R.round_close _ _).2, (R.round_close _ _).1, (R.round_close _ _).2⟩

/-- [mem.res.pool.mem]/4: a value of zero supplied to the constructor is not
reported as zero: it is replaced by the (positive) default and rounding keeps a
positive size positive. -/
theorem PoolResource.optionsRounded_zero_replaced (R : Rounding) (G : PoolGranularity)
    (s : PoolResourceState) (P : PoolImplementation) (h : s.opts.max_blocks_per_chunk = 0) :
    (PoolResource.optionsRounded R G s P).max_blocks_per_chunk ≠ 0 := by
  unfold PoolResource.optionsRounded
  simp only [PoolOptions.effectiveMaxBlocks, h, true_or, ite_true]
  exact Nat.ne_of_gt (R.round_pos _ _ P.default_pos.1)

/-- [mem.res.pool.mem]/4: a value supplied to the constructor that is neither
zero nor above its limit is reported exactly when it is a multiple of the
granularity. -/
theorem PoolResource.optionsRounded_eq (R : Rounding) (G : PoolGranularity)
    (s : PoolResourceState) (P : PoolImplementation)
    (h1 : s.opts.max_blocks_per_chunk ≠ 0)
    (h2 : s.opts.max_blocks_per_chunk ≤ P.maxBlocksPerChunkLimit)
    (hm : ∃ k, s.opts.max_blocks_per_chunk = k * G.maxBlocksStep) :
    (PoolResource.optionsRounded R G s P).max_blocks_per_chunk = s.opts.max_blocks_per_chunk := by
  unfold PoolResource.optionsRounded
  rw [PoolOptions.effectiveMaxBlocks_eq s.opts P h1 h2]
  exact Rounding.round_of_multiple hm

/-- [mem.res.pool.mem]/4: the effective values are reported exactly when both
are multiples of the granularity; in particular for a granularity of one. -/
theorem PoolResource.optionsRounded_exact (R : Rounding) (G : PoolGranularity)
    (s : PoolResourceState) (P : PoolImplementation)
    (hm1 : ∃ k, s.opts.effectiveMaxBlocks P = k * G.maxBlocksStep)
    (hm2 : ∃ k, s.opts.effectiveLargestBlock P = k * G.largestBlockStep) :
    PoolResource.optionsRounded R G s P = PoolResource.options s P := by
  have h1 : R.round G.maxBlocksStep (s.opts.effectiveMaxBlocks P) = s.opts.effectiveMaxBlocks P :=
    Rounding.round_of_multiple hm1
  have h2 : R.round G.largestBlockStep (s.opts.effectiveLargestBlock P) =
      s.opts.effectiveLargestBlock P := Rounding.round_of_multiple hm2
  unfold PoolResource.optionsRounded PoolResource.options
  rw [h1, h2]

/-- Rounding to a granularity of one: every size is a multiple of one. -/
theorem PoolGranularity.unit_multiples (n : Nat) : ∃ k, n = k * (1 : Nat) := ⟨n, by omega⟩

/-- [mem.res.pool.mem]/4: with a granularity of one `options()` reports the
effective values, i.e. `PoolResource.options`. -/
theorem PoolResource.optionsRounded_unit (R : Rounding) (s : PoolResourceState)
    (P : PoolImplementation) :
    PoolResource.optionsRounded R ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩ s P =
      PoolResource.options s P :=
  PoolResource.optionsRounded_exact R _ s P (PoolGranularity.unit_multiples _)
    (PoolGranularity.unit_multiples _)

/-- [mem.res.pool.mem]/5-7: when a request is fulfilled directly from the
upstream resource, the returned storage meets the `memory_resource` return
requirements ([mem.res.private]/3) provided the upstream resource conforms. -/
theorem PoolResource.doAllocate_large_satisfies {W : Type} (ops : ResourceOps W)
    (hops : UpstreamConforms ops) {s : PoolResourceState}
    {bytes alignment : Nat} {w : W} (hp : isPowerOfTwo alignment = true)
    (blk : Block) (w' : W)
    (ha : ops.allocate s.upstream bytes alignment w = Except.ok (blk, w')) :
    Satisfies blk bytes alignment :=
  hops s.upstream bytes alignment w blk w' hp ha

/-- [mem.res.pool.mem]/5-7: hence the block returned by `do_allocate` for a
request exceeding every pool's block size satisfies the return requirements. -/
theorem PoolResource.doAllocate_large_returns {W : Type} (ops : ResourceOps W)
    (hops : UpstreamConforms ops) (s : PoolResourceState) (bytes alignment : Nat)
    (w : W) (hp : isPowerOfTwo alignment = true)
    (h : ∀ p ∈ s.pools, p.blockSize < bytes)
    (blk : Block) (w' : W)
    (ha : ops.allocate s.upstream bytes alignment w = Except.ok (blk, w')) :
    PoolResource.doAllocate P ops s bytes alignment w =
        Except.ok (blk, { s with largeBlocks := blk :: s.largeBlocks }, w') ∧
      Satisfies blk bytes alignment :=
  ⟨PoolResource.doAllocate_large P ops s bytes alignment w h ha,
    PoolResource.doAllocate_large_satisfies ops hops hp blk w' ha⟩

end CppStd.Memory.Part05
