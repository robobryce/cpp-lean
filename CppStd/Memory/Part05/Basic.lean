import CppStd.Core

/-!
# Shared vocabulary of [mem.res] and [allocator.adaptor]

Memory is modelled as an abstract address space: a pointer is an address, a
`Block` is a region of allocated storage, and sizes are natural numbers.
A memory resource object is an object of some class derived from
`memory_resource`; its behaviour is given by a `MemoryResourceClass W`, which is
parameterized by a world type `W` that stands for the rest of the program
(every other memory resource object). Derived classes reach other resources
through `ResourceOps W`, which is the `memory_resource` public interface
([mem.res.public]) applied to objects living in `W`.

Note: `size_t` ([support.c.headers], [basic.fundamental]/2) is an unsigned
integer type whose width is implementation-defined. It is modelled as the
unbounded naturals `Nat` (called `Size` in docstrings); the largest value is
an explicit parameter (`TypeLayout.sizeTMax`). An object pointer value
([basic.compound]) is an address, also a `Nat` (called `Pointer`). No
abbreviations are defined for them so that arithmetic automation sees `Nat`.
-/

namespace CppStd.Memory.Part05

/-- The null pointer value ([conv.ptr]). -/
def null : Nat := 0

/-- A region of allocated storage ([basic.stc.dynamic.allocation]): address,
size in bytes and the alignment it was allocated with. -/
structure Block where
  /-- Address of the first byte. -/
  addr : Nat
  /-- Number of bytes. -/
  size : Nat
  /-- Alignment the storage was requested with. -/
  alignment : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [mem.res.private]/2: `alignment` is a power of two. -/
def isPowerOfTwo : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => (n + 2) % 2 == 0 && isPowerOfTwo ((n + 2) / 2)

theorem isPowerOfTwo_two : isPowerOfTwo 2 = true := by simp [isPowerOfTwo]

/-- `p` is aligned to `a`. -/
def IsAligned (p : Nat) (a : Nat) : Prop := a ≠ 0 ∧ p % a = 0

/-- Smallest multiple of `a` (positive) that is at least `p`. -/
def alignUp (p : Nat) (a : Nat) : Nat := ((p + a - 1) / a) * a

theorem alignUp_ge (p : Nat) {a : Nat} (h : 0 < a) : p ≤ alignUp p a := by
  have hm : (p + a - 1) % a < a := Nat.mod_lt _ h
  have hm' : (p + a - 1) % a ≤ a - 1 := Nat.le_pred_of_lt hm
  have hle : (p + a - 1) % a ≤ p + a - 1 := Nat.mod_le _ _
  have h1 : p + a - 1 - (a - 1) = p := by
    rw [Nat.sub_sub, Nat.add_comm 1 (a - 1), Nat.sub_add_cancel h]
    omega
  calc p = p + a - 1 - (a - 1) := h1.symm
    _ ≤ p + a - 1 - (p + a - 1) % a := Nat.sub_le_sub_left hm' _
    _ = alignUp p a := by
      unfold alignUp
      rw [Nat.mul_comm]
      refine (Nat.sub_eq_iff_eq_add hle).2 ?_
      exact (Nat.div_add_mod (p + a - 1) a).symm

theorem alignUp_aligned (p : Nat) {a : Nat} : alignUp p a % a = 0 := by
  unfold alignUp
  exact Nat.mul_mod_left ((p + a - 1) / a) a

/-- A pointer to a suitable created object within a region of storage
([intro.object], [mem.res.public]/2). -/
structure SuitableObject (blk : Block) : Type where
  ptr : Nat
  within : blk.addr ≤ ptr ∧ ptr ≤ blk.addr + blk.size

/-- A block holds at least `bytes` bytes and starts aligned to `alignment`:
the return requirement of every `do_allocate` ([mem.res.private]/3). -/
def Satisfies (blk : Block) (bytes alignment : Nat) : Prop :=
  bytes ≤ blk.size ∧ blk.alignment = alignment ∧ IsAligned blk.addr alignment

/-- A block `b` lies at address `p` with the given size and alignment. -/
def AtAddress (blk : Block) (p : Nat) (bytes alignment : Nat) : Prop :=
  blk.addr = p ∧ blk.size = bytes ∧ blk.alignment = alignment

/-! ## Exceptions -/

/-- Exceptions thrown by the facilities of [mem.res]. -/
inductive Exception where
  /-- `std::bad_alloc`. -/
  | badAlloc
  /-- `std::bad_array_new_length`. -/
  | badArrayNewLength
  /-- Any other exception object, e.g. one thrown by a constructor. -/
  | arbitrary (tag : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A computation that either returns a value or throws. -/
abbrev Throws (α : Type) := Except Exception α

/-! ## The `memory_resource` interface seen from a derived class -/

/-- The `memory_resource` public interface ([mem.res.public]) applied to the
memory resource objects of a world `W`: `r` is the address of the object. -/
structure ResourceOps (W : Type) where
  /-- `r->allocate(bytes, alignment)` ([mem.res.public]/1-3). -/
  allocate : Nat → Nat → Nat → W → Throws (Block × W)
  /-- `r->deallocate(p, bytes, alignment)` ([mem.res.public]/4). -/
  deallocate : Nat → Nat → Nat → Nat → W → W
  /-- `*r == *other` ([mem.res.eq]/1). -/
  isEqual : Nat → Nat → W → Bool
  /-- `get_default_resource()`: the current value of the default memory
  resource pointer ([mem.res.global]/6). -/
  getDefault : W → Nat
  /-- `set_default_resource(r)`: sets the default memory resource pointer and
  returns the previous value ([mem.res.global]/3-5). -/
  setDefault : Nat → W → Nat × W

/-! ## [mem.res.class.general]: classes derived from `memory_resource` -/

/-- A class derived from `memory_resource` ([mem.res.class.general]/1). The
draft defines `memory_resource` as an abstract interface to an unbounded set
of classes; each such class supplies the private virtual functions of
[mem.res.private] together with the bookkeeping that [mem.res.private]/4 and
[mem.res.private]/7 refer to: `provides` is the set of blocks the object has
handed out (and not yet reclaimed), `accepts` the set of blocks whose storage
the object can dispose of. -/
structure MemoryResourceClass (W : Type) where
  /-- State of one object of the class. -/
  State : Type
  /-- `do_allocate(bytes, alignment)` on the object at address `this`
  ([mem.res.private]/1-3). -/
  doAllocate : ResourceOps W → W → Nat → State → Nat → Nat →
      Throws (Block × State × W)
  /-- `do_deallocate(p, bytes, alignment)` ([mem.res.private]/4-6). Throws
  nothing, so the world is transformed unconditionally. -/
  doDeallocate : ResourceOps W → W → Nat → State → Nat → Nat → Nat →
      State × W
  /-- `do_is_equal(other)` on the object at address `this` ([mem.res.private]/7). -/
  doIsEqual : Nat → State → Nat → Bool
  /-- Blocks this object has allocated and not yet reclaimed. -/
  provides : State → Block → Prop
  /-- Blocks whose storage this object can dispose of. -/
  accepts : State → Block → Prop

/-- An object of any class derived from `memory_resource`, as found in a
world: its class together with its state. -/
abbrev AnyResource (W : Type) : Type 1 := (D : MemoryResourceClass W) × D.State

/-- Memory allocated from the object `(C, s)` can be deallocated from the
object `(D, o)` and vice versa: the meaning of `do_is_equal` ([mem.res.private]/7). -/
def DeallocationCompatible {W : Type} (C : MemoryResourceClass W) (s : C.State)
    (D : MemoryResourceClass W) (o : D.State) : Prop :=
  (∀ blk, C.provides s blk → D.accepts o blk) ∧ (∀ blk, D.provides o blk → C.accepts s blk)

/-- The requirements the draft places on a class derived from `memory_resource`
([mem.res.private]), relative to `lookup`, which gives the class and state of
the memory resource object living at an address. -/
structure ConformsToMemoryResource {W : Type} (C : MemoryResourceClass W)
    (lookup : W → Nat → Option (AnyResource W)) : Prop where
  /-- [mem.res.private]/1, /3: for a power-of-two `alignment`, `do_allocate`
  either throws or returns storage of at least `bytes` bytes aligned to
  `alignment`. -/
  doAllocate_returns : ∀ (_ops : ResourceOps W) w this s bytes alignment,
      isPowerOfTwo alignment = true →
      C.doAllocate ops w this s bytes alignment = Except.ok (blk, s', w') →
      Satisfies blk bytes alignment
  /-- [mem.res.private]/7: if `do_is_equal(other)` is `true` then memory
  allocated from `*this` can be deallocated from `other` and vice versa. -/
  doIsEqual_sound : ∀ (_ops : ResourceOps W) w this s other,
      C.doIsEqual this s other = true → lookup w other = some ⟨D, o⟩ →
      DeallocationCompatible C s D o
  /-- Every block the object has handed out is one it can dispose of. -/
  provides_accepts : ∀ s blk, C.provides s blk → C.accepts s blk

/-- [mem.res.private]/4: precondition of `do_deallocate(p, bytes, alignment)`:
`p` was returned from a prior call to `allocate(bytes, alignment)` on this
object and the storage has not yet been deallocated. Modelled as: a block at
`p` with the given size and alignment is among the blocks the object provides. -/
def DeallocatePrecondition {W : Type} (C : MemoryResourceClass W) (s : C.State)
    (p : Nat) (bytes alignment : Nat) : Prop :=
  ∃ blk, C.provides s blk ∧ AtAddress blk p bytes alignment

/-! ## Powers of two -/

theorem half_eq (m : Nat) (h : (m + 2) % 2 = 0) : (m + 2) / 2 * 2 = m + 2 := by
  have h0 := Nat.div_add_mod (m + 2) 2
  rw [h] at h0
  omega

theorem isPowerOfTwo_iff (n : Nat) : isPowerOfTwo n = true ↔ ∃ k, n = 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n, ih with
    | 0, _ => simp only [isPowerOfTwo]; exact ⟨fun h => absurd h (by simp), fun ⟨k, hk⟩ => absurd hk (by have := Nat.two_pow_pos k; omega)⟩
    | 1, _ => simp [isPowerOfTwo]; exact ⟨0, rfl⟩
    | m + 2, ih =>
      simp only [isPowerOfTwo, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h
        have h2 : isPowerOfTwo ((m + 2) / 2) = true := h.2
        have hm : (m + 2) % 2 = 0 := by simpa using h.1
        have hlt : (m + 2) / 2 < m + 2 := by
          have := half_eq m hm
          omega
        obtain ⟨k, hk⟩ := (ih _ hlt).mp h2
        refine ⟨k + 1, ?_⟩
        have h5 := half_eq m hm
        rw [hk] at h5
        rw [Nat.pow_succ]
        exact h5.symm
      · intro h
        obtain ⟨k, hk⟩ := h
        cases k with
        | zero => omega
        | succ k =>
          have hm : (m + 2) % 2 = 0 := by rw [hk, Nat.pow_succ, Nat.mul_comm]; simp
          have hk' : (m + 2) / 2 = 2 ^ k := by
            rw [hk, Nat.pow_succ, Nat.mul_comm]
            exact Nat.mul_div_cancel_left _ (by omega)
          have hlt : (m + 2) / 2 < m + 2 := by
            have := half_eq m hm
            omega
          refine ⟨hm, ?_⟩
          exact (ih _ hlt).mpr ⟨k, hk'⟩

theorem isPowerOfTwo_dvd {a b : Nat} (ha : isPowerOfTwo a = true) (hb : isPowerOfTwo b = true)
    (h : a ≤ b) : a ∣ b := by
  obtain ⟨i, rfl⟩ := isPowerOfTwo_iff a |>.mp ha
  obtain ⟨j, rfl⟩ := isPowerOfTwo_iff b |>.mp hb
  have hij : i ≤ j := by
    cases Nat.lt_or_ge j i with
    | inl h => exact absurd (Nat.pow_lt_pow_of_lt Nat.one_lt_two h) (by omega)
    | inr h => exact h
  exact Nat.pow_dvd_pow 2 hij

theorem alignUp_eq_of_aligned {p a : Nat} (h : p % a = 0) : ((p + a - 1) / a) * a = p := by
  cases a with
  | zero => simp at h; subst h; rfl
  | succ a =>
    have hq : p / (a + 1) * (a + 1) = p := by
      have h2 := Nat.div_add_mod p (a + 1)
      rw [h] at h2
      rw [Nat.mul_comm (a + 1)] at h2
      omega
    have h1 : p / (a + 1) * (a + 1) ≤ p + (a + 1) - 1 := by omega
    have h2 : p + (a + 1) - 1 < (p / (a + 1) + 1) * (a + 1) := by
      rw [Nat.succ_mul]
      have h3 : p + (a + 1) - 1 = p + a := by omega
      rw [h3]
      omega
    rw [Nat.div_eq_of_lt_le h1 h2]
    omega

/-- If `p` is already aligned to `a`, `alignUp` leaves it unchanged. -/
theorem alignUp_eq_of_aligned' {p a : Nat} (h : p % a = 0) : alignUp p a = p :=
  alignUp_eq_of_aligned h

theorem isPowerOfTwo_pos {a : Nat} (h : isPowerOfTwo a = true) : 0 < a := by
  cases a with
  | zero => simp [isPowerOfTwo] at h
  | succ a => omega

end CppStd.Memory.Part05

/-! ## Powers of two and alignment -/


/-- Decidable equality on `Except` (not provided by the core library for the
`Throws` results used throughout this unit). -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
    match a, b with
    | .ok a, .ok b =>
        if h : a = b then isTrue (congrArg Except.ok h) else isFalse (fun e => h (Except.ok.inj e))
    | .error a, .error b =>
        if h : a = b then isTrue (congrArg Except.error h) else isFalse (fun e => h (Except.error.inj e))
    | .ok _, .error _ => isFalse (fun e => nomatch e)
    | .error _, .ok _ => isFalse (fun e => nomatch e)
