import CppStd.Core
import CppStd.Memory.Part01.Basic

/-!
# [ptr.align] Pointer alignment, [obj.lifetime] Explicit lifetime management

Addresses are natural numbers (byte addresses); the null pointer value is
`none` of `Option Nat`.
-/

namespace CppStd.Memory.Part01

/-! ## Powers of two -/

/-- [ptr.align]/1, /5, /10: "is a power of two". -/
def IsPowerOfTwo (n : Nat) : Prop := ∃ k, n = 2 ^ k

/-- [ptr.align]/1, /5, /10: executable test for "is a power of two". -/
def isPowerOfTwo (n : Nat) : Bool := (List.range (n + 1)).any fun k => 2 ^ k == n

/-- [ptr.align]/1 (supporting definition): The executable test decides `IsPowerOfTwo`. -/
theorem isPowerOfTwo_iff (n : Nat) : isPowerOfTwo n = true ↔ IsPowerOfTwo n := by
  unfold isPowerOfTwo IsPowerOfTwo
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, (by simpa using hk : 2 ^ k = n).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, by simp⟩
    rw [List.mem_range]
    have := Nat.lt_two_pow_self (n := k)
    omega

/-- [ptr.align]/1 (supporting definition): A power of two is positive. -/
theorem IsPowerOfTwo.pos {n : Nat} (h : IsPowerOfTwo n) : 0 < n := by
  obtain ⟨k, rfl⟩ := h
  exact Nat.two_pow_pos k

#guard [1, 2, 4, 8, 16, 4096].all isPowerOfTwo
#guard [0, 3, 6, 12, 100].all (!isPowerOfTwo ·)

/-! ## [ptr.align]: `align` -/

/-- [ptr.align]/2: the first address not less than `p` that is aligned by
`a`. -/
def alignUp (p a : Nat) : Nat := p + (a - p % a) % a

/-- [ptr.align]/2 (supporting definition): `alignUp p a` is aligned by `a`. -/
theorem alignUp_mod (p a : Nat) (ha : 0 < a) : alignUp p a % a = 0 := by
  unfold alignUp
  · have hr := Nat.mod_lt p ha
    by_cases h0 : p % a = 0
    · simp [h0]
    · have h1 : (a - p % a) % a = a - p % a := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : p + (a - p % a) = a * (p / a + 1) := by
        have := Nat.div_add_mod p a
        rw [Nat.mul_add]; omega
      rw [h2]; exact Nat.mul_mod_right a _

/-- [ptr.align]/2 (supporting definition): `alignUp p a` is not below `p`. -/
theorem le_alignUp (p a : Nat) : p ≤ alignUp p a := Nat.le_add_right _ _

/-- [ptr.align]/2 "the first possible address": every aligned address at or
after `p` is at or after `alignUp p a`. -/
theorem alignUp_le {p a q : Nat} (hpq : p ≤ q) (hq : q % a = 0) : alignUp p a ≤ q := by
  unfold alignUp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using hpq
  · have hr := Nat.mod_lt p ha
    by_cases h0 : p % a = 0
    · simpa [h0] using hpq
    · have h1 : (a - p % a) % a = a - p % a := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hp := Nat.div_add_mod p a
      have hq' : a * (q / a) = q := by have := Nat.div_add_mod q a; omega
      have hlt : p / a < q / a := by
        apply Nat.lt_of_not_le
        intro hle
        have := Nat.mul_le_mul_left a hle
        omega
      have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega

/-- [ptr.align]/2 (supporting definition): The alignment padding is less than the alignment. -/
theorem alignUp_sub_lt (p a : Nat) (ha : 0 < a) : alignUp p a - p < a := by
  unfold alignUp
  have := Nat.mod_lt (a - p % a) ha
  omega

/-- [ptr.align]/1–4: the arguments `ptr` and `space` of `align`, which the
function reads and updates. -/
structure AlignArgs where
  ptr : Nat
  space : Nat
  deriving Repr, DecidableEq

/-- [ptr.align]/1 *Preconditions* of `align`: `alignment` is a power of two,
and `ptr` represents the address of contiguous storage of at least `space`
bytes (`storage b` holds iff byte address `b` belongs to that storage). -/
def AlignPre (storage : Nat → Prop) (alignment : Nat) (args : AlignArgs) : Prop :=
  IsPowerOfTwo alignment ∧ ∀ b, args.ptr ≤ b → b < args.ptr + args.space → storage b

/-- [ptr.align]/2: "it is possible to fit `size` bytes of storage aligned by
`alignment` into the buffer pointed to by `ptr` with length `space`": some
aligned address `q` in the buffer has `size` bytes of the buffer after it. -/
def CanFit (alignment size : Nat) (args : AlignArgs) : Prop :=
  ∃ q, args.ptr ≤ q ∧ q % alignment = 0 ∧ q + size ≤ args.ptr + args.space

/-- [ptr.align]/2–3: `std::align`. Returns the updated `ptr`/`space` and the
function's return value (`none` is the null pointer).

*Effects*: if the aligned storage fits, updates `ptr` to the first possible
address of such storage and decreases `space` by the number of bytes used
for alignment; otherwise does nothing. *Returns*: a null pointer if the
requested aligned buffer would not fit, otherwise the adjusted `ptr`. -/
def align (alignment size : Nat) (args : AlignArgs) : AlignArgs × Option Nat :=
  let q := alignUp args.ptr alignment
  let pad := q - args.ptr
  if pad + size ≤ args.space then
    (⟨q, args.space - pad⟩, some q)
  else
    (args, none)

/-- [ptr.align]/2: the executable condition of `align` is exactly `CanFit`. -/
theorem align_fits_iff (alignment size : Nat) (args : AlignArgs) (ha : 0 < alignment) :
    (alignUp args.ptr alignment - args.ptr) + size ≤ args.space ↔
      CanFit alignment size args := by
  constructor
  · intro h
    refine ⟨alignUp args.ptr alignment, le_alignUp _ _, alignUp_mod _ _ ha, ?_⟩
    have := le_alignUp args.ptr alignment
    omega
  · rintro ⟨q, hq1, hq2, hq3⟩
    have := alignUp_le hq1 hq2
    have := le_alignUp args.ptr alignment
    omega

/-- [ptr.align]/3: `align` returns a null pointer iff the requested aligned
buffer would not fit. -/
theorem align_null_iff (alignment size : Nat) (args : AlignArgs) (ha : 0 < alignment) :
    (align alignment size args).2 = none ↔ ¬ CanFit alignment size args := by
  rw [← align_fits_iff _ _ _ ha]
  unfold align
  simp only
  split <;> simp [*]

/-- [ptr.align]/2 "Otherwise, the function does nothing". -/
theorem align_unchanged_of_not_fit {alignment size : Nat} {args : AlignArgs}
    (ha : 0 < alignment) (h : ¬ CanFit alignment size args) :
    (align alignment size args).1 = args := by
  rw [← align_fits_iff _ _ _ ha] at h
  simp [align, h]

/-- [ptr.align]/2–3: the result of `align` when the storage fits. -/
theorem align_eq_of_fit {alignment size : Nat} {args : AlignArgs}
    (h : (alignUp args.ptr alignment - args.ptr) + size ≤ args.space) :
    align alignment size args =
      (⟨alignUp args.ptr alignment, args.space - (alignUp args.ptr alignment - args.ptr)⟩,
        some (alignUp args.ptr alignment)) := by
  simp [align, h]

/-- [ptr.align]/2–3 on success: the returned pointer is the updated `ptr`;
it is aligned, it is the first aligned address in the buffer, `size` bytes
fit after it in the remaining `space`, and `ptr + space` (the end of the
buffer) is unchanged — `space` decreased by exactly the bytes used for
alignment. -/
theorem align_success {alignment size : Nat} {args : AlignArgs} {q : Nat}
    (ha : 0 < alignment) (h : (align alignment size args).2 = some q) :
    (align alignment size args).1.ptr = q ∧
    q % alignment = 0 ∧
    args.ptr ≤ q ∧
    (∀ q', args.ptr ≤ q' → q' % alignment = 0 → q ≤ q') ∧
    size ≤ (align alignment size args).1.space ∧
    (align alignment size args).1.space = args.space - (q - args.ptr) ∧
    q + (align alignment size args).1.space = args.ptr + args.space := by
  have hle := le_alignUp args.ptr alignment
  by_cases hfit : (alignUp args.ptr alignment - args.ptr) + size ≤ args.space
  · rw [align_eq_of_fit hfit] at h ⊢
    have hq : alignUp args.ptr alignment = q := Option.some.inj h
    subst hq
    refine ⟨rfl, alignUp_mod _ _ ha, hle, fun q' h1 h2 => alignUp_le h1 h2, ?_, rfl, ?_⟩
    · show size ≤ args.space - (alignUp args.ptr alignment - args.ptr); omega
    · show alignUp args.ptr alignment + (args.space - (alignUp args.ptr alignment - args.ptr))
        = args.ptr + args.space
      omega
  · simp [align, hfit] at h

/-- [ptr.align]/4 (note): after a successful call the updated arguments
again satisfy the storage precondition, so `align` can be called repeatedly
on the same buffer. -/
theorem align_pre_preserved {storage : Nat → Prop} {alignment size : Nat} {args : AlignArgs}
    (hpre : AlignPre storage alignment args) (alignment' : Nat)
    (ha' : IsPowerOfTwo alignment') :
    AlignPre storage alignment' (align alignment size args).1 := by
  refine ⟨ha', ?_⟩
  unfold align
  simp only
  have hle := le_alignUp args.ptr alignment
  split
  · intro b h1 h2
    apply hpre.2 b <;> simp only at h1 h2 <;> omega
  · exact hpre.2

-- A 16-byte buffer at address 1001: 4 bytes aligned by 8 start at 1008 and leave 9 bytes.
#guard align 8 4 ⟨1001, 16⟩ == (⟨1008, 9⟩, some 1008)
-- Already aligned: nothing is consumed.
#guard align 8 4 ⟨1008, 9⟩ == (⟨1008, 9⟩, some 1008)
-- Repeated use on the same buffer ([ptr.align]/4): bump past the 4 bytes, then align to 4.
#guard align 4 4 ⟨1012, 5⟩ == (⟨1012, 5⟩, some 1012)
-- Does not fit: arguments unchanged, null returned.
#guard align 8 12 ⟨1001, 16⟩ == (⟨1001, 16⟩, none)
#guard align 64 1 ⟨1001, 16⟩ == (⟨1001, 16⟩, none)

/-! ## [ptr.align]: `assume_aligned`, `is_sufficiently_aligned` -/

/-- What [ptr.align] needs to know about the object a pointer points to:
its address and its type. "Has alignment `N`" ([basic.align]) means that the
address is a multiple of `N`. -/
structure PointedObject where
  address : Nat
  type : QualType

/-- [ptr.align]/6, [basic.align]: object `X` has alignment (at least) `n`. -/
def PointedObject.hasAlignment (x : PointedObject) (n : Nat) : Bool := x.address % n == 0

/-- [ptr.align]/5–8: `assume_aligned<N, T>(ptr)`. `similar` is the
"similar types" relation of [conv.qual]; `pointsTo` gives the object the
pointer points to, if any. -/
structure AssumeAligned (similar : QualType → QualType → Prop)
    (pointsTo : Nat → Option PointedObject) (n : Nat) (t : QualType) where
  /-- /5 *Mandates*: `N` is a power of two. -/
  mandates : IsPowerOfTwo n
  /-- The argument. -/
  ptr : Nat

namespace AssumeAligned
variable {similar : QualType → QualType → Prop} {pointsTo : Nat → Option PointedObject}
  {n : Nat} {t : QualType}

/-- [ptr.align]/6 *Preconditions*: `ptr` points to an object `X` of a type
similar to `T`, where `X` has alignment `N`. -/
def Pre (c : AssumeAligned similar pointsTo n t) : Prop :=
  ∃ x, pointsTo c.ptr = some x ∧ similar x.type t ∧ x.hasAlignment n = true

/-- [ptr.align]/6: the behavior of a call: undefined if the precondition
does not hold ([structure.specifications]). -/
def behavior (c : AssumeAligned similar pointsTo n t) [Decidable c.Pre] : BehaviorClass :=
  if c.Pre then .defined else .undefined

/-- [ptr.align]/7 *Returns*: `ptr`. -/
def returns (c : AssumeAligned similar pointsTo n t) : Nat := c.ptr

/-- [ptr.align]/8 *Throws*: nothing — the set of exceptions the call can
exit with is empty (`E` is the type of exception objects). -/
def throws (_ : AssumeAligned similar pointsTo n t) (E : Type) : E → Prop := fun _ => False

/-- [ptr.align]/6–7: under the precondition the returned pointer points to an
object whose address is a multiple of `N`. -/
theorem returns_aligned (c : AssumeAligned similar pointsTo n t) (h : c.Pre) :
    ∃ x, pointsTo c.returns = some x ∧ x.address % n = 0 := by
  obtain ⟨x, hx, _, ha⟩ := h
  exact ⟨x, hx, by simpa [PointedObject.hasAlignment] using ha⟩

end AssumeAligned

/-- [ptr.align]/10 *Mandates* of `is_sufficiently_aligned<Alignment, T>`:
`Alignment` is a power of two. -/
def isSufficientlyAlignedMandates (alignment : Nat) : Conformance :=
  if isPowerOfTwo alignment then .wellFormed else .illFormed

/-- [ptr.align]/11 *Preconditions* of `is_sufficiently_aligned`: `p` points
to an object `X` of a type similar to `T`. -/
def IsSufficientlyAlignedPre (similar : QualType → QualType → Prop)
    (pointsTo : Nat → Option PointedObject) (t : QualType) (p : Nat) : Prop :=
  ∃ x, pointsTo p = some x ∧ similar x.type t

/-- [ptr.align]/12 *Returns*: `true` if `X` has alignment at least
`Alignment`, otherwise `false`. ([ptr.align]/13 *Throws*: nothing — the
function is total and pure.) -/
def isSufficientlyAligned (alignment : Nat) (x : PointedObject) : Bool :=
  x.hasAlignment alignment

/-- [ptr.align]/6, /12: `is_sufficiently_aligned<N>` returning `true` is
exactly the alignment part of the precondition of `assume_aligned<N>`. -/
theorem assumeAligned_pre_iff {similar : QualType → QualType → Prop}
    {pointsTo : Nat → Option PointedObject} {n : Nat} {t : QualType}
    (c : AssumeAligned similar pointsTo n t) :
    c.Pre ↔ ∃ x, pointsTo c.ptr = some x ∧ similar x.type t ∧
      isSufficientlyAligned n x = true := Iff.rfl

/-- [ptr.align]/12 (supporting definition): An object with a stricter power-of-two alignment is sufficiently aligned
for every weaker one. -/
theorem isSufficientlyAligned_mono {j k : Nat} (h : j ≤ k) (x : PointedObject)
    (hx : isSufficientlyAligned (2 ^ k) x = true) : isSufficientlyAligned (2 ^ j) x = true := by
  simp only [isSufficientlyAligned, PointedObject.hasAlignment, beq_iff_eq] at hx ⊢
  have hd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 h
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hx))

#guard isSufficientlyAlignedMandates 16 == .wellFormed
#guard isSufficientlyAlignedMandates 24 == .illFormed
#guard isSufficientlyAligned 8 ⟨1008, Example.int⟩
#guard !isSufficientlyAligned 32 ⟨1008, Example.int⟩

/-! ## [obj.lifetime] -/

/-- Properties of types that [obj.lifetime] refers to and that are defined
in [basic.types], [dcl.init.aggr], [expr.sizeof], [basic.align]. -/
structure TypeProps where
  /-- `sizeof(T)`; `none` for an incomplete type ([term.incomplete.type]). -/
  sizeof : QualType → Option Nat
  /-- `alignof(T)`. -/
  alignof : QualType → Nat
  /-- [term.implicit.lifetime.type]. -/
  implicitLifetime : QualType → Bool
  /-- [dcl.init.aggr]: aggregate. -/
  aggregate : QualType → Bool
  /-- [term.trivially.copyable.type]. -/
  triviallyCopyable : QualType → Bool
  /-- `size_t(-1)`, the maximum value of `size_t`. -/
  sizeMax : Nat
  /-- [expr.sizeof]: the size of "array of `n` `T`" is `n * sizeof(T)`. -/
  sizeof_array : ∀ (t : QualType) (n s : Nat), sizeof t = some s →
    sizeof (.mk {} (.array t (some n))) = some (n * s)
  /-- [basic.align]: an array has the alignment of its element type. -/
  alignof_array : ∀ (t : QualType) (n : Nat), alignof (.mk {} (.array t (some n))) = alignof t
  /-- [basic.types.general]: an array type is an implicit-lifetime type. -/
  implicitLifetime_array : ∀ (t : QualType) (n : Nat),
    implicitLifetime (.mk {} (.array t (some n))) = true

/-- [obj.lifetime]/1 (supporting definition): A complete type ([term.incomplete.type]). -/
def TypeProps.complete (tp : TypeProps) (t : QualType) : Bool := (tp.sizeof t).isSome

/-- [obj.lifetime]/1 *Mandates* of `start_lifetime<T>`: `T` is a complete
type and an implicit-lifetime aggregate type. -/
def startLifetimeMandates (tp : TypeProps) (t : QualType) : Conformance :=
  if tp.complete t && tp.implicitLifetime t && tp.aggregate t then .wellFormed else .illFormed

/-- [obj.lifetime]/2 *Effects* of `start_lifetime(r)` on the set of objects
within their lifetime ([basic.life]), `alive`: if the object referenced by
`r` is already within its lifetime, no effects; otherwise its lifetime
begins. No other object (in particular no subobject) is affected. -/
def startLifetime {Obj : Type} [DecidableEq Obj] (alive : Obj → Bool) (r : Obj) : Obj → Bool :=
  if alive r then alive else fun o => if o = r then true else alive o

/-- [obj.lifetime]/2: afterwards the object is within its lifetime. -/
theorem startLifetime_alive {Obj : Type} [DecidableEq Obj] (alive : Obj → Bool) (r : Obj) :
    startLifetime alive r r = true := by
  unfold startLifetime; split <;> simp [*]

/-- [obj.lifetime]/2 "no effects" if already within its lifetime. -/
theorem startLifetime_of_alive {Obj : Type} [DecidableEq Obj] (alive : Obj → Bool) (r : Obj)
    (h : alive r = true) : startLifetime alive r = alive := by
  simp [startLifetime, h]

/-- [obj.lifetime]/2 (note): "no subobject has its lifetime started" — the
lifetime status of every other object is unchanged. -/
theorem startLifetime_other {Obj : Type} [DecidableEq Obj] (alive : Obj → Bool) (r o : Obj)
    (h : o ≠ r) : startLifetime alive r o = alive o := by
  unfold startLifetime; split <;> simp [*]

/-- [obj.lifetime]/2: `start_lifetime` is idempotent. -/
theorem startLifetime_idem {Obj : Type} [DecidableEq Obj] (alive : Obj → Bool) (r : Obj) :
    startLifetime (startLifetime alive r) r = startLifetime alive r :=
  startLifetime_of_alive _ _ (startLifetime_alive alive r)

/-- [obj.lifetime]/2 (note): if `r` denotes a member of a union `U`, it
becomes the active member of `U` ([class.union]). `active` maps each union
object to its active member. -/
def startLifetimeUnionMember {U M : Type} [DecidableEq U] (active : U → Option M)
    (u : U) (member : M) : U → Option M :=
  fun u' => if u' = u then some member else active u'

/-- [obj.lifetime]/5 (supporting definition): The value of an object created by `start_lifetime_as`. -/
inductive CreatedValue (V : Type) where
  /-- Determined as for `bit_cast` from the object representation. -/
  | determined (v : V)
  /-- [obj.lifetime]/5: unspecified (can be indeterminate). -/
  | unspecified
  deriving Repr, DecidableEq

/-- [obj.lifetime]/5 (supporting definition): An object in storage: address, type and value. -/
structure StoredObject (V : Type) where
  address : Nat
  type : QualType
  value : CreatedValue V

/-- The abstract memory state [obj.lifetime] speaks about. -/
structure Memory (V : Type) where
  /-- Byte address belongs to allocated storage ([basic.stc]). -/
  allocated : Nat → Prop
  /-- Contents of the byte at an address. -/
  byte : Nat → Nat
  /-- The objects that exist ([intro.object]). -/
  IsObject : StoredObject V → Prop

/-- [obj.lifetime]/5 (supporting definition): The contents of the storage `[p, p + n)`. -/
def Memory.contents {V : Type} (m : Memory V) (p n : Nat) : List Nat :=
  (List.range n).map fun i => m.byte (p + i)

/-- [obj.lifetime]/4, /8: the region `[p, p + n)` "denotes a region of
allocated storage that is a subset of the region of storage reachable
through `p`" (`reachable`: [basic.compound]). -/
def RegionOk {V : Type} (m : Memory V) (reachable : Nat → Prop) (p n : Nat) : Prop :=
  ∀ b, p ≤ b → b < p + n → m.allocated b ∧ reachable b

/-- [obj.lifetime]/3 *Mandates* of `start_lifetime_as<T>`: `T` is an
implicit-lifetime type and not an incomplete type. -/
def startLifetimeAsMandates (tp : TypeProps) (t : QualType) : Conformance :=
  if tp.implicitLifetime t && tp.complete t then .wellFormed else .illFormed

/-- [obj.lifetime]/4 *Preconditions* of `start_lifetime_as<T>(p)`:
`[p, (char*)p + sizeof(T))` denotes a region of allocated storage that is a
subset of the region of storage reachable through `p` and suitably aligned
for the type `T`. -/
def StartLifetimeAsPre {V : Type} (tp : TypeProps) (m : Memory V) (reachable : Nat → Prop)
    (t : QualType) (p : Nat) : Prop :=
  ∃ s, tp.sizeof t = some s ∧ RegionOk m reachable p s ∧ p % tp.alignof t = 0

/-- [obj.lifetime]/5 *Effects* and /6 *Returns* of `start_lifetime_as<T>(p)`
as a relation between the memory before (`pre`) and after (`post`) and the
returned pointer `ret`. `bitCast U bytes` is the value `bit_cast<U>` yields
for the object representation `bytes` ([bit.cast]); `none` if `bit_cast`
does not produce a determinate value.

* Objects are implicitly created within the region: an object `a` of type
  `T` whose address is `p`, and objects nested within `a`. Every created
  object lies within the region; nothing else is created or destroyed
  outside it.
* The object representation of `a` is the contents of the storage prior to
  the call; the storage is not accessed (so no byte changes).
* The value of each created object of trivially copyable type `U` is
  determined as for `bit_cast<U>`; the value of any other created object is
  unspecified.
* Returns a pointer to `a`. -/
structure StartLifetimeAsPost {V : Type} (tp : TypeProps)
    (bitCast : QualType → List Nat → Option V)
    (pre post : Memory V) (t : QualType) (p : Nat) (ret : Nat) : Prop where
  /-- The storage is not accessed. -/
  bytes_unchanged : post.byte = pre.byte
  /-- Allocation is unchanged. -/
  allocated_unchanged : ∀ b, post.allocated b ↔ pre.allocated b
  /-- The object `a` of type `T` whose address is `p`. -/
  created : ∃ a, post.IsObject a ∧ a.address = p ∧ a.type = t
  /-- Created objects are within the denoted region (`a` or nested in it). -/
  created_within : ∀ o, post.IsObject o → ¬ pre.IsObject o →
    ∃ s so, tp.sizeof t = some s ∧ tp.sizeof o.type = some so ∧
      p ≤ o.address ∧ o.address + so ≤ p + s
  /-- Value of a created object of trivially copyable type. -/
  value_triviallyCopyable : ∀ o, post.IsObject o → ¬ pre.IsObject o →
    tp.triviallyCopyable o.type = true → ∀ so, tp.sizeof o.type = some so →
      o.value = match bitCast o.type (pre.contents o.address so) with
        | some v => .determined v
        | none => .unspecified
  /-- Value of any other created object is unspecified. -/
  value_other : ∀ o, post.IsObject o → ¬ pre.IsObject o →
    tp.triviallyCopyable o.type = false → o.value = .unspecified
  /-- /6 *Returns*: a pointer to `a`. -/
  returns : ret = p

/-- [obj.lifetime]/5: "the object representation of `a` is the contents of
the storage prior to the call". -/
theorem StartLifetimeAsPost.objectRepresentation {V : Type} {tp : TypeProps}
    {bitCast : QualType → List Nat → Option V} {pre post : Memory V} {t : QualType}
    {p ret : Nat} (h : StartLifetimeAsPost tp bitCast pre post t p ret) (s : Nat) :
    post.contents p s = pre.contents p s := by
  simp [Memory.contents, h.bytes_unchanged]

/-- [obj.lifetime]/7 *Mandates* of `start_lifetime_as_array<T>`: `T` is a
complete type. -/
def startLifetimeAsArrayMandates (tp : TypeProps) (t : QualType) : Conformance :=
  if tp.complete t then .wellFormed else .illFormed

/-- [obj.lifetime]/9 (supporting definition): The type "array of `n` `T`". -/
def arrayOf (t : QualType) (n : Nat) : QualType := .mk {} (.array t (some n))

/-- [obj.lifetime]/8 *Preconditions* of `start_lifetime_as_array<T>(p, n)`
(`p = none` is a null pointer): `p` is suitably aligned for an array of `T`
or is null; `n <= size_t(-1) / sizeof(T)`; if `n > 0`, the region
`[(char*)p, (char*)p + n * sizeof(T))` is allocated storage reachable
through `p`. -/
def StartLifetimeAsArrayPre {V : Type} (tp : TypeProps) (m : Memory V)
    (reachable : Nat → Prop) (t : QualType) (p : Option Nat) (n : Nat) : Prop :=
  ∃ s, tp.sizeof t = some s ∧
    (∀ a, p = some a → a % tp.alignof (arrayOf t n) = 0) ∧
    n ≤ tp.sizeMax / s ∧
    (0 < n → ∃ a, p = some a ∧ RegionOk m reachable a (n * s))

/-- [obj.lifetime]/9 *Effects* and /10 *Returns* of
`start_lifetime_as_array<T>(p, n)`: if `n > 0`, equivalent to
`start_lifetime_as<U>(p)` where `U` is "array of `n` `T`", returning a
pointer to the first element of the created array; otherwise no effects,
returning a pointer that compares equal to `p`. -/
def StartLifetimeAsArrayPost {V : Type} (tp : TypeProps)
    (bitCast : QualType → List Nat → Option V) (pre post : Memory V) (t : QualType)
    (p : Option Nat) (n : Nat) (ret : Option Nat) : Prop :=
  if n = 0 then
    (post.byte = pre.byte ∧ (∀ b, post.allocated b ↔ pre.allocated b) ∧
      (∀ o, post.IsObject o ↔ pre.IsObject o)) ∧ ret = p
  else
    ∃ a r, p = some a ∧ ret = some r ∧
      StartLifetimeAsPost tp bitCast pre post (arrayOf t n) a r

/-- [obj.lifetime]/8 vs /4: for `n > 0` the precondition of
`start_lifetime_as_array<T>(p, n)` implies that of the
`start_lifetime_as<T[n]>(p)` call it is equivalent to. -/
theorem startLifetimeAsArrayPre_imp {V : Type} {tp : TypeProps} {m : Memory V}
    {reachable : Nat → Prop} {t : QualType} {p : Option Nat} {n : Nat} (hn : 0 < n)
    (h : StartLifetimeAsArrayPre tp m reachable t p n) :
    ∃ a, p = some a ∧ StartLifetimeAsPre tp m reachable (arrayOf t n) a := by
  obtain ⟨s, hs, hal, _, hreg⟩ := h
  obtain ⟨a, ha, hr⟩ := hreg hn
  exact ⟨a, ha, n * s, tp.sizeof_array t n s hs, hr, hal a ha⟩

/-- [obj.lifetime]/7 vs /3: the array type used by /9 satisfies the
*Mandates* of `start_lifetime_as`. -/
theorem startLifetimeAsMandates_array {tp : TypeProps} {t : QualType} (n : Nat)
    (h : startLifetimeAsArrayMandates tp t = .wellFormed) :
    startLifetimeAsMandates tp (arrayOf t n) = .wellFormed := by
  unfold startLifetimeAsArrayMandates at h
  unfold startLifetimeAsMandates
  have hc : tp.complete t = true := by
    cases hh : tp.complete t <;> simp [hh] at h ⊢
  have : tp.complete (arrayOf t n) = true := by
    unfold TypeProps.complete at hc ⊢
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
    simp [arrayOf, tp.sizeof_array t n s hs]
  have hi : tp.implicitLifetime (arrayOf t n) = true := tp.implicitLifetime_array t n
  simp [this, hi]

/-- [obj.lifetime]/10: the returned pointer compares equal to `p` in both
cases (the first element of the array has the array's address). -/
theorem StartLifetimeAsArrayPost.ret_eq {V : Type} {tp : TypeProps}
    {bitCast : QualType → List Nat → Option V} {pre post : Memory V} {t : QualType}
    {p : Option Nat} {n : Nat} {ret : Option Nat}
    (h : StartLifetimeAsArrayPost tp bitCast pre post t p n ret) : ret = p := by
  unfold StartLifetimeAsArrayPost at h
  split at h
  · exact h.2
  · obtain ⟨a, r, hp, hr, hpost⟩ := h
    rw [hp, hr, hpost.returns]

end CppStd.Memory.Part01
