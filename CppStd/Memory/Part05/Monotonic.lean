import CppStd.Memory.Part05.Basic

/-!
# [mem.res.monotonic.buffer]: class `monotonic_buffer_resource`

A `monotonic_buffer_resource` keeps a current buffer and bumps a pointer
through it; when the remaining space does not fit a request it obtains a new
buffer from the upstream resource, whose size grows geometrically with each
replenishment. The class is given as a `MemoryResourceClass W` over an
arbitrary world, and its `do_allocate` is proved to meet the return
requirement of [mem.res.private]/3 whenever the upstream resource does.
-/

namespace CppStd.Memory.Part05

/-! ## Implementation choices ([mem.res.monotonic.buffer.ctor], /2 and /4) -/

/-- An *implementation-defined* growth factor "which need not be integral"
([mem.res.monotonic.buffer.ctor]/4, [mem.res.monotonic.buffer.mem]/4): a
rational number greater than one. -/
structure GrowthFactor where
  /-- Numerator. -/
  num : Nat
  /-- Denominator (positive). -/
  den : Nat
  den_pos : 0 < den
  /-- The factor is greater than one, so it increases sizes. -/
  increases : den < num

/-- Grow `n` by the factor: `n * num / den`. -/
def GrowthFactor.grow (g : GrowthFactor) (n : Nat) : Nat := n * g.num / g.den

@[simp] theorem GrowthFactor.grow_zero (g : GrowthFactor) : g.grow 0 = 0 := by
  simp [GrowthFactor.grow]

/-- Growing never decreases a size. -/
theorem GrowthFactor.grow_ge (g : GrowthFactor) (n : Nat) : n ≤ g.grow n := by
  unfold GrowthFactor.grow
  calc n = g.den * n / g.den := (Nat.mul_div_cancel_left n g.den_pos).symm
    _ = n * g.den / g.den := by rw [Nat.mul_comm]
    _ ≤ n * g.num / g.den := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt g.increases))

/-- Growing by a factor of `k + 1` multiplies by `k + 1`. -/
theorem GrowthFactor.grow_integral (g : GrowthFactor) {k : Nat} (h : g.num = g.den * (k + 1))
    (n : Nat) : g.grow n = n * (k + 1) := by
  unfold GrowthFactor.grow
  rw [h, ← Nat.mul_assoc, Nat.mul_comm n g.den, Nat.mul_assoc, Nat.mul_div_cancel_left _ g.den_pos]

/-- Implementation-defined quantities of `monotonic_buffer_resource`. -/
structure MonotonicImplementation where
  /-- *Implementation-defined* default `next_buffer_size`
  ([mem.res.monotonic.buffer.ctor]/2). -/
  defaultNextBufferSize : Nat
  defaultNextBufferSize_pos : 0 < defaultNextBufferSize
  /-- *Implementation-defined* growth factor
  ([mem.res.monotonic.buffer.ctor]/4, [mem.res.monotonic.buffer.mem]/4). -/
  growth : GrowthFactor
  /-- `next_buffer_size` is set to *at least* `initial_size`
  ([mem.res.monotonic.buffer.ctor]/2): the implementation's choice. -/
  chooseInitialSize : Nat → Nat
  chooseInitialSize_ge : ∀ n, n ≤ chooseInitialSize n
  /-- The alignment `m`, *not less than* `alignment`, requested from the
  upstream resource ([mem.res.monotonic.buffer.mem]/4). -/
  chooseUpstreamAlignment : Nat → Nat
  chooseUpstreamAlignment_ge : ∀ a, a ≤ chooseUpstreamAlignment a
  /-- The requested alignment is a power of two. -/
  chooseUpstreamAlignment_pow : ∀ a, isPowerOfTwo (chooseUpstreamAlignment a) = true

/-! ## Abstract state -/

/-- The current buffer: base address, size and the number of bytes already
handed out. -/
structure Buffer where
  base : Nat
  size : Nat
  used : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only state of `monotonic_buffer_resource`
([mem.res.monotonic.buffer.general], synopsis) together with what
`release()` ([mem.res.monotonic.buffer.mem]/1) needs: the buffers obtained
from the upstream resource and not yet released, the blocks handed out, and
the initial configuration that `release()` restores. -/
structure MonotonicBufferState where
  /-- `memory_resource* upstream_rsrc`. -/
  upstream_rsrc : Nat
  /-- `void* current_buffer`. -/
  current_buffer : Option Buffer
  /-- `size_t next_buffer_size`. -/
  next_buffer_size : Nat
  /-- Buffers obtained from `upstream_rsrc->allocate()` and not yet released. -/
  owned : List Block
  /-- Blocks returned by `do_allocate` (none is ever reclaimed before
  `release()`). -/
  live : List Block
  /-- The values of `current_buffer` and `next_buffer_size` at construction. -/
  initial : Option (Nat × Nat) × Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## [mem.res.monotonic.buffer.ctor]: constructors and destructor -/

variable (I : MonotonicImplementation)

/-- [mem.res.monotonic.buffer.ctor]/1-2: `monotonic_buffer_resource(upstream)`.
*Expects*: `upstream` is the address of a valid memory resource.
*Effects*: sets `upstream_rsrc` to `upstream`, `current_buffer` to `nullptr`
and `next_buffer_size` to an implementation-defined size. -/
def MonotonicBufferState.mkWithUpstream (upstream : Nat) : MonotonicBufferState :=
  { upstream_rsrc := upstream, current_buffer := none, next_buffer_size := I.defaultNextBufferSize,
    owned := [], live := [], initial := (none, I.defaultNextBufferSize) }

/-- [mem.res.monotonic.buffer.ctor]/1: precondition of the constructors:
`upstream` is the address of a valid memory resource. -/
def ValidResource (upstream : Nat) : Prop := upstream ≠ null

/-- [mem.res.monotonic.buffer.ctor]/1-2: `monotonic_buffer_resource(initial_size,
upstream)`. *Expects*: `initial_size` is greater than zero. *Effects*: sets
`upstream_rsrc` to `upstream`, `current_buffer` to `nullptr` and
`next_buffer_size` to at least `initial_size`. -/
def MonotonicBufferState.mkWithSize (initial_size upstream : Nat) : MonotonicBufferState :=
  { MonotonicBufferState.mkWithUpstream I upstream with
    next_buffer_size := I.chooseInitialSize initial_size,
    initial := (none, I.chooseInitialSize initial_size) }

/-- [mem.res.monotonic.buffer.ctor]/3-4: `monotonic_buffer_resource(buffer,
buffer_size, upstream)`. *Expects*: `upstream` is the address of a valid
memory resource and `buffer_size` is no larger than the number of bytes in
`buffer` (a property of the caller's buffer). *Effects*: sets
`upstream_rsrc` to `upstream`, `current_buffer` to `buffer`, and
`next_buffer_size` to `buffer_size` (but not less than 1), then increases
`next_buffer_size` by the growth factor. -/
def MonotonicBufferState.mkWithBuffer (buffer buffer_size upstream : Nat) : MonotonicBufferState :=
  { MonotonicBufferState.mkWithUpstream I upstream with
    current_buffer := some (Buffer.mk buffer buffer_size 0),
    next_buffer_size := I.growth.grow (max 1 buffer_size),
    initial := (some (buffer, buffer_size), I.growth.grow (max 1 buffer_size)) }

theorem MonotonicBufferState.mkWithUpstream_effects (upstream : Nat) :
    (MonotonicBufferState.mkWithUpstream I upstream).upstream_rsrc = upstream ∧
      (MonotonicBufferState.mkWithUpstream I upstream).current_buffer = none := ⟨rfl, rfl⟩

theorem MonotonicBufferState.mkWithSize_effects (initial_size upstream : Nat) :
    (MonotonicBufferState.mkWithSize I initial_size upstream).upstream_rsrc = upstream ∧
      (MonotonicBufferState.mkWithSize I initial_size upstream).current_buffer = none ∧
      initial_size ≤ (MonotonicBufferState.mkWithSize I initial_size upstream).next_buffer_size :=
  ⟨rfl, rfl, I.chooseInitialSize_ge initial_size⟩

theorem MonotonicBufferState.mkWithBuffer_effects (buffer buffer_size upstream : Nat) :
    (MonotonicBufferState.mkWithBuffer I buffer buffer_size upstream).upstream_rsrc = upstream ∧
      (MonotonicBufferState.mkWithBuffer I buffer buffer_size upstream).current_buffer =
        some ⟨buffer, buffer_size, 0⟩ ∧
      (MonotonicBufferState.mkWithBuffer I buffer buffer_size upstream).next_buffer_size =
        I.growth.grow (max 1 buffer_size) := ⟨rfl, rfl, rfl⟩

/-- [mem.res.monotonic.buffer.ctor]/4: `next_buffer_size` after construction
with a buffer is at least `buffer_size` (but not less than 1) and is
increased by the growth factor. -/
theorem MonotonicBufferState.mkWithBuffer_next_ge (buffer buffer_size upstream : Nat) :
    max 1 buffer_size ≤ (MonotonicBufferState.mkWithBuffer I buffer buffer_size upstream).next_buffer_size :=
  I.growth.grow_ge _

/-! ## [mem.res.monotonic.buffer.mem]: members -/

variable {W : Type} (ops : ResourceOps W)

/-- The upstream resource meets the return requirement of [mem.res.private]/3
through the `memory_resource` interface: a successful allocation yields
storage of at least the requested size, aligned to the requested alignment. -/
def UpstreamConforms (ops : ResourceOps W) : Prop :=
  ∀ (r : Nat) bytes alignment (w : W) (blk : Block) (w' : W), isPowerOfTwo alignment = true →
    ops.allocate r bytes alignment w = Except.ok (blk, w') → Satisfies blk bytes alignment

/-- An address aligned to a power of two `m` is aligned to every power of two
`alignment ≤ m`. -/
theorem IsAligned.of_le {p m : Nat} (h1 : IsAligned p m) (hm : isPowerOfTwo m = true)
    {alignment : Nat} (hp : isPowerOfTwo alignment = true) (hge : alignment ≤ m) :
    p % alignment = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (isPowerOfTwo_dvd hp hm hge) (Nat.dvd_of_mod_eq_zero h1.2))

/-- A block carved out at `alignUp x alignment` meets the return requirement
of [mem.res.private]/3. -/
theorem satisfies_alignUp (x bytes alignment : Nat) (hp : isPowerOfTwo alignment = true) :
    Satisfies ⟨alignUp x alignment, bytes, alignment⟩ bytes alignment := by
  exact ⟨Nat.le_refl _, rfl, Nat.ne_of_gt (isPowerOfTwo_pos hp), alignUp_aligned x⟩

/-- The unused space in buffer `buf` can fit a block of `bytes` bytes aligned
to `alignment` ([mem.res.monotonic.buffer.mem]/4). -/
def Buffer.fits (buf : Buffer) (bytes alignment : Nat) : Bool :=
  decide (alignUp (buf.base + buf.used) alignment + bytes ≤ buf.base + buf.size)

/-- Replenishment ([mem.res.monotonic.buffer.mem]/4): obtain a new buffer from
the upstream resource, grow `next_buffer_size`, and carve the block out of the
new buffer. -/
def MonotonicBuffer.newBuffer (I : MonotonicImplementation) (ops : ResourceOps W)
    (s : MonotonicBufferState) (bytes alignment : Nat) (w : W) :
    Throws (Block × MonotonicBufferState × W) :=
  match ops.allocate s.upstream_rsrc (max bytes s.next_buffer_size)
      (I.chooseUpstreamAlignment alignment) w with
  | Except.error e => Except.error e
  | Except.ok (blk, w') =>
    let start := alignUp blk.addr alignment
    Except.ok (Block.mk start bytes alignment,
      {
        s with
        current_buffer := some (Buffer.mk blk.addr blk.size (start + bytes - blk.addr)),
        next_buffer_size := I.growth.grow s.next_buffer_size,
        owned := blk :: s.owned, live := Block.mk start bytes alignment :: s.live }, w')

/-- [mem.res.monotonic.buffer.mem]/4: `do_allocate(bytes, alignment)`.
If the unused space in `current_buffer` can fit the block, allocate it from
the current buffer; otherwise set `current_buffer` to `upstream_rsrc->allocate(n,
m)` with `n` not less than `max(bytes, next_buffer_size)` and `m` not less
than `alignment`, increase `next_buffer_size` by the growth factor, and
allocate the block from the new buffer. -/
def MonotonicBuffer.doAllocate (I : MonotonicImplementation) (ops : ResourceOps W)
    (s : MonotonicBufferState) (bytes alignment : Nat) (w : W) : Throws (Block × MonotonicBufferState × W) :=
  match s.current_buffer with
  | some buf =>
      if buf.fits bytes alignment then
        let start := alignUp (buf.base + buf.used) alignment
        Except.ok (Block.mk start bytes alignment,
          { s with
current_buffer := some (Buffer.mk buf.base buf.size (start + bytes - buf.base)),
            live := Block.mk start bytes alignment :: s.live }, w)
      else MonotonicBuffer.newBuffer I ops s bytes alignment w
  | none => MonotonicBuffer.newBuffer I ops s bytes alignment w

/-- [mem.res.monotonic.buffer.mem]/4: a successful replenishment returns a
block at the start of the new buffer, which is aligned and large enough when
the upstream resource conforms; the new buffer is owned afterwards. -/
theorem MonotonicBuffer.newBuffer_returns (I : MonotonicImplementation) (_hops : UpstreamConforms ops)
    {s : MonotonicBufferState}
    {bytes alignment : Nat} {w : W} {blk : Block} {s' : MonotonicBufferState} {w' : W}
    (hp : isPowerOfTwo alignment = true)
    (h : MonotonicBuffer.newBuffer I ops s bytes alignment w = Except.ok (blk, s', w')) :
    Satisfies blk bytes alignment ∧ s'.owned.length = s.owned.length + 1 := by
  unfold MonotonicBuffer.newBuffer at h
  cases ha : ops.allocate s.upstream_rsrc (max bytes s.next_buffer_size)
      (I.chooseUpstreamAlignment alignment) w with
  | error e => rw [ha] at h; contradiction
  | ok a =>
    obtain ⟨b, w1⟩ := a
    rw [ha] at h
    have hinj := (Except.ok.inj h).symm
    obtain ⟨rfl, rfl, rfl⟩ := hinj
    exact ⟨satisfies_alignUp _ _ _ hp, rfl⟩

/-- [mem.res.monotonic.buffer.mem]/6-8: `do_deallocate(p, bytes, alignment)`:
effects none, throws nothing; memory used increases monotonically until
destruction. -/
def MonotonicBuffer.doDeallocate (s : MonotonicBufferState) (_p _bytes _alignment : Nat)
    (w : W) : MonotonicBufferState × W :=
  (s, w)

/-- [mem.res.monotonic.buffer.mem]/7: `do_deallocate` has no effect. -/
theorem MonotonicBuffer.doDeallocate_none (s : MonotonicBufferState) (p bytes alignment : Nat)
    (w : W) : MonotonicBuffer.doDeallocate s p bytes alignment w = (s, w) := rfl

/-- [mem.res.monotonic.buffer.mem]/10: `do_is_equal(other)` returns
`this == &other`. -/
def MonotonicBuffer.doIsEqual (this : Nat) (_s : MonotonicBufferState) (other : Nat) : Bool :=
  this == other

variable (I : MonotonicImplementation)

/-- Blocks handed out by the resource: `live`. -/
def MonotonicBuffer.provides (s : MonotonicBufferState) (blk : Block) : Prop := blk ∈ s.live

/-- The resource can dispose of a block exactly if it was returned by
`do_allocate` and not yet released: `do_deallocate` never reclaims storage, so
the live blocks are precisely the accepted ones ([mem.res.class.public]/3). -/
def MonotonicBuffer.accepts (s : MonotonicBufferState) (blk : Block) : Prop := blk ∈ s.live

/-- [mem.res.monotonic.buffer.mem]/1-2: `release()` calls
`upstream_rsrc->deallocate()` as necessary to release all allocated memory,
even if blocks have not been deallocated, and resets `current_buffer` and
`next_buffer_size` to their initial values at construction. -/
def MonotonicBuffer.release (ops : ResourceOps W) (s : MonotonicBufferState) (w : W) : MonotonicBufferState × W :=
  let w' := s.owned.foldl (fun w blk => ops.deallocate s.upstream_rsrc blk.addr blk.size blk.alignment w) w
  let reset : MonotonicBufferState :=
    { s with
current_buffer := s.initial.1.map (fun b => Buffer.mk b.1 b.2 0),
      next_buffer_size := s.initial.2, owned := [], live := [] }
  (reset, w')

/-- [mem.res.monotonic.buffer.mem]/1: after `release()` no buffer is owned
and the initial configuration is restored. -/
theorem MonotonicBuffer.release_effects (s : MonotonicBufferState) (w : W) :
    (MonotonicBuffer.release ops s w).1.owned = [] ∧
      (MonotonicBuffer.release ops s w).1.next_buffer_size = s.initial.2 ∧
      (MonotonicBuffer.release ops s w).1.current_buffer = s.initial.1.map (fun b => ⟨b.1, b.2, 0⟩) := by
  simp [MonotonicBuffer.release]

/-- [mem.res.monotonic.buffer.mem]/3: `upstream_resource()` returns
`upstream_rsrc`. -/
def MonotonicBuffer.upstream_resource (s : MonotonicBufferState) : Nat := s.upstream_rsrc

/-- [mem.res.monotonic.buffer.general], synopsis and [mem.res.monotonic.buffer.ctor]/5:
the destructor calls `release()`. -/
def MonotonicBuffer.destroy (ops : ResourceOps W) (s : MonotonicBufferState) (w : W) :
    MonotonicBufferState × W :=
  MonotonicBuffer.release ops s w

/-- The class `monotonic_buffer_resource` as a class derived from
`memory_resource`. -/
def monotonicBufferResourceClass (I : MonotonicImplementation) (W : Type) :
    MemoryResourceClass W where
  State := MonotonicBufferState
  doAllocate ops w _this s bytes alignment := MonotonicBuffer.doAllocate I ops s bytes alignment w
  doDeallocate _ops w _this s p bytes alignment := MonotonicBuffer.doDeallocate s p bytes alignment w
  doIsEqual := MonotonicBuffer.doIsEqual
  provides := MonotonicBuffer.provides
  accepts := MonotonicBuffer.accepts

/-- [mem.res.monotonic.buffer.mem]/5: if the upstream resource conforms,
`do_allocate` returns storage of at least `bytes` bytes aligned to
`alignment` (the requirement of [mem.res.private]/3). -/
theorem MonotonicBuffer.doAllocate_returns (hops : UpstreamConforms ops) {s : MonotonicBufferState}
    {bytes alignment : Nat} {w : W} {blk : Block} {s' : MonotonicBufferState} {w' : W}
    (hp : isPowerOfTwo alignment = true)
    (h : MonotonicBuffer.doAllocate I ops s bytes alignment w = Except.ok (blk, s', w')) :
    Satisfies blk bytes alignment := by
  cases hb : s.current_buffer with
  | none =>
    simp only [MonotonicBuffer.doAllocate, hb] at h
    exact (MonotonicBuffer.newBuffer_returns ops I hops hp h).1
  | some buf =>
    by_cases hf : buf.fits bytes alignment = true
    · simp only [MonotonicBuffer.doAllocate, hb, hf, ite_true] at h
      cases h
      exact satisfies_alignUp _ _ _ hp
    · have hf' : ¬ (buf.fits bytes alignment = true) := hf
      simp only [MonotonicBuffer.doAllocate, hb] at h
      rw [ite_eq_right hf'] at h
      exact (MonotonicBuffer.newBuffer_returns ops I hops hp h).1

/-- [mem.res.private]/7: `do_is_equal` is sound for `monotonic_buffer_resource`:
if it answers `true` for `other`, the object at `other` is this object
(it answers `this == &other`), whose blocks it can dispose of. -/
theorem MonotonicBuffer.doIsEqual_sound (lookup : W → Nat → Option (AnyResource W))
    {w : W} {this : Nat} {s : MonotonicBufferState} {other : Nat} {D : MemoryResourceClass W}
    {o : D.State}
    (hstate : lookup w this = some ⟨monotonicBufferResourceClass I W, s⟩)
    (h : MonotonicBuffer.doIsEqual this s other = true)
    (hl : lookup w other = some ⟨D, o⟩) :
    DeallocationCompatible (monotonicBufferResourceClass I W) s D o := by
  have heq : this = other := Nat.eq_of_beq_eq_true h
  rw [← heq] at hl
  have hinj := Option.some.inj (hstate.symm.trans hl)
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj hinj
  exact ⟨fun blk h => h, fun blk h => h⟩

/-- [mem.res.private]/4: every block the object has handed out is one it can
dispose of, since `do_deallocate` has no effect and `release()` is the only
operation that reclaims storage. -/
theorem MonotonicBuffer.provides_accepts (s : MonotonicBufferState) (blk : Block) :
    MonotonicBuffer.provides s blk → MonotonicBuffer.accepts s blk := fun h => h

end CppStd.Memory.Part05
