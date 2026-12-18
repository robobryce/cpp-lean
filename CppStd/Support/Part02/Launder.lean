import CppStd.Core
import CppStd.Support.Part02.New

/-!
# [ptr.launder] Pointer optimization barrier, [hardware.interference]
-/

namespace CppStd.Support.Part02

/-! ## [ptr.launder] Pointer optimization barrier -/

/-- Lifetime state of an object ([basic.life]), as relevant to
[ptr.launder]/2. -/
inductive ObjLifetime where
  /-- Within its lifetime. -/
  | withinLifetime
  /-- An array element subobject whose containing array object is at the
  given address. -/
  | arrayElement (containingArray : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- An object in memory ([intro.object]) with its type, address and lifetime
state. -/
structure MemoryObject where
  /-- The type of the object. -/
  typ : CppType
  /-- The address of the first byte of the object. -/
  addr : Nat
  /-- Lifetime state. -/
  lifetime : ObjLifetime
  deriving Inhabited

/-- Memory: the object, if any, located at each address. -/
def Memory := Nat → Option MemoryObject

/-- `isWithinLifetime mem l`: `l` is within its lifetime, or is an array
element whose containing array object is within its lifetime. -/
def isWithinLifetime (mem : Memory) : ObjLifetime → Bool
  | .withinLifetime => true
  | .arrayElement c => (mem c).map (fun o => o.lifetime == .withinLifetime) |>.getD false

/-- [ptr.launder]/1 (Mandates): `!is_function_v<T> && !is_void_v<T>`. -/
def launderMandate (T : CppType) : Bool := !T.isFunction && !T.isVoid

#guard launderMandate (.fundamental .int) = true
#guard launderMandate (.fundamental .void) = false
#guard launderMandate (.pointer (.unqual (.fundamental .int))) = true

/-- Similarity of types ([conv.qual]); only reflexivity is needed here. -/
structure TypeSimilarity where
  /-- `sim a b`: `a` is similar to `b`. -/
  sim : CppType → CppType → Prop
  /-- Every type is similar to itself. -/
  refl : ∀ t, sim t t

/-- Reachability of bytes through a pointer ([basic.compound]): the set of
addresses of bytes reachable through a pointer value. -/
structure Reachability where
  /-- `reachable p b`: byte `b` is reachable through pointer `p`. -/
  reachable : PtrValue → Nat → Prop

/-- [ptr.launder]/3 (Returns): a value of type `T*` that points to `X`;
its value is the (converted) value of `p`. -/
def launder (_T : CppType) (p : PtrValue) : PtrValue := p

/-- [ptr.launder]/2 (Preconditions): `p` represents the address `A` of a
byte in memory; an object `X` whose type is similar to `T` is located at
`A` and is within its lifetime or an array element subobject whose containing
array object is within its lifetime; all bytes reachable through the result
are reachable through `p`. -/
structure LaunderPreconditions (S : TypeSimilarity) (R : Reachability) (mem : Memory)
    (T : CppType) (p : PtrValue) : Prop where
  /-- `p` represents the address `A` of a byte in memory. -/
  p_addr : ∃ A, p = some A
  /-- The object `X` located at `A`, similar to `T`, is within its lifetime
  or an array element whose containing array object is within its lifetime. -/
  X : ∃ X : MemoryObject, X.addr = p_addr.choose ∧ S.sim X.typ T ∧
    isWithinLifetime mem X.lifetime = true
  /-- All bytes of storage reachable through the result are reachable
  through `p`. -/
  reachable : ∀ b, R.reachable (launder T p) b → R.reachable p b

/-- The result points to `X`. -/
theorem launder_points_to_X (S : TypeSimilarity) (R : Reachability) (mem : Memory)
    (T : CppType) (p : PtrValue) (h : LaunderPreconditions S R mem T p) :
    ∃ X : MemoryObject, launder T p = some X.addr ∧ S.sim X.typ T := by
  obtain ⟨X, haddr, hsim, _⟩ := h.X
  refine ⟨X, ?_, hsim⟩
  rw [launder, h.p_addr.choose_spec, haddr]

/-- [ptr.launder]/4 (Remarks): the invocation may be used in a core constant
expression if and only if the (converted) value of its argument may be used
in place of the invocation: the two values are equal. -/
theorem launder_constant_expression (usable : PtrValue → Prop) (_T : CppType) (p : PtrValue) :
    usable (launder T p) ↔ usable p := Iff.rfl

/-! ### The example of [ptr.launder]/6 -/

/-- The conditions of [basic.life]/8 under which, after a new object is
created in the storage occupied by an existing object, a pointer to the
original object can be used to refer to the new object. -/
structure Replacement where
  /-- The new object is of the same type as the original object. -/
  sameType : Bool
  /-- The original object is a const complete object. -/
  origConstComplete : Bool
  /-- The original object is a base class subobject. -/
  origBase : Bool
  /-- The original object is a member subobject declared with
  `[[no_unique_address]]` ([basic.life]/8). -/
  origNoUniqueAddress : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether the pointer to the original object refers to the new object. -/
def Replacement.pointerUsable (r : Replacement) : Bool :=
  r.sameType && !r.origConstComplete && !r.origBase && !r.origNoUniqueAddress

/-- The result of reading `p->n` after the replacement: the new value if
`p` refers to the new object, undefined behavior otherwise. -/
inductive Access where
  /-- The value read. -/
  | value (n : Int)
  /-- Undefined behavior. -/
  | undefined
  deriving Repr, DecidableEq, Inhabited

/-- Reading through the original pointer. -/
def readThroughOriginal (r : Replacement) (newValue : Int) : Access :=
  if r.pointerUsable then .value newValue else .undefined

/-- Reading through `std::launder(p)`: the pointer points to the new object. -/
def readThroughLaundered (newValue : Int) : Access := .value newValue

/- [ptr.launder]/6 example: `struct X { int n; }; const X *p = new const X{3};`
the constant `a = p->n` is 3; after `new (const_cast<X*>(p)) const X{5}` the
original object is a const complete object, so `p` does not refer to the new
object and `b = p->n` has undefined behavior, while
`c = std::launder(p)->n` is well-defined and 5. -/
#guard readThroughOriginal { sameType := true, origConstComplete := false, origBase := false, origNoUniqueAddress := false } 3
  == .value 3
#guard readThroughOriginal { sameType := true, origConstComplete := true, origBase := false, origNoUniqueAddress := false } 5
  == .undefined
#guard readThroughLaundered 5 == .value 5

/- A base class subobject or a `[[no_unique_address]]` member behaves like
the const complete object: not usable without `std::launder`. -/
#guard readThroughOriginal { sameType := true, origConstComplete := false, origBase := true, origNoUniqueAddress := false } 5
  == .undefined
#guard readThroughOriginal { sameType := true, origConstComplete := false, origBase := false, origNoUniqueAddress := true } 5
  == .undefined
#guard readThroughOriginal { sameType := false, origConstComplete := false, origBase := false, origNoUniqueAddress := false } 5
  == .undefined

/-! ## [hardware.interference] Hardware interference size -/

/-- The two implementation-defined hardware interference sizes with their
constraints. `maxAlign` is `alignof(max_align_t)` ([support.types]). -/
structure InterferenceSizes where
  /-- `alignof(std::max_align_t)`. -/
  maxAlign : Nat
  /-- `hardware_destructive_interference_size`: the minimum recommended
  offset between two concurrently-accessed objects to avoid additional
  performance degradation due to contention introduced by the
  implementation ([hardware.interference]/1). -/
  destructive : Nat
  /-- `hardware_constructive_interference_size`: the maximum recommended size
  of contiguous memory occupied by two objects accessed with temporal
  locality by concurrent threads ([hardware.interference]/2). -/
  constructive : Nat
  /-- [hardware.interference]/1: it shall be at least
  `alignof(max_align_t)`. -/
  destructive_ge : maxAlign ≤ destructive
  /-- [hardware.interference]/2: it shall be at least
  `alignof(max_align_t)`. -/
  constructive_ge : maxAlign ≤ constructive

/-- Both sizes are at least the maximal alignment. -/
theorem InterferenceSizes.le_destructive (s : InterferenceSizes) : s.maxAlign ≤ s.destructive := s.destructive_ge

theorem InterferenceSizes.le_constructive (s : InterferenceSizes) : s.maxAlign ≤ s.constructive := s.constructive_ge

/-- Two distinct multiples of a positive `d` that are ordered differ by at
least `d`. -/
theorem multiples_apart (d a b : Nat) (hd : d ≠ 0) (m n : Nat) (ha : a = d * m)
    (hb : b = d * n) (h : a < b) : d ≤ b - a := by
  have hlt : d * m < d * n := by rw [← ha, ← hb]; exact h
  have hmn : m < n := Nat.lt_of_mul_lt_mul_left hlt
  have : 0 < d := Nat.pos_of_ne_zero hd
  have h1 : d + d * m ≤ d * n := by
    have : d * (m + 1) ≤ d * n := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hmn)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at this
    exact this
  rw [hb, ha]
  exact Nat.le_sub_of_add_le h1

/-- [hardware.interference]/1 example: `struct keep_apart` has two
`atomic<int>` members each aligned to `hardware_destructive_interference_size`. -/
structure KeepApart (s : InterferenceSizes) where
  /-- Offset of `cat`. -/
  cat : Nat
  /-- Offset of `dog`. -/
  dog : Nat
  cat_aligned : cat % s.destructive = 0
  dog_aligned : dog % s.destructive = 0
  distinct : cat ≠ dog

/-- Two distinct members aligned to the destructive interference size are at
least that far apart, as the example intends. -/
theorem KeepApart.apart (s : InterferenceSizes) (k : KeepApart s) :
    s.destructive ≤ k.dog - k.cat ∨ s.destructive ≤ k.cat - k.dog := by
  have hd : s.destructive ≠ 0 := fun h => k.distinct (by
    have h1 : k.cat = 0 := by rw [← k.cat_aligned, h, Nat.mod_zero]
    have h2 : k.dog = 0 := by rw [← k.dog_aligned, h, Nat.mod_zero]
    rw [h1, h2])
  have hc : k.cat = s.destructive * (k.cat / s.destructive) := by
    calc k.cat = s.destructive * (k.cat / s.destructive) + k.cat % s.destructive :=
        (Nat.div_add_mod k.cat s.destructive).symm
      _ = s.destructive * (k.cat / s.destructive) := by
        rw [k.cat_aligned, Nat.add_zero]
  have ho : k.dog = s.destructive * (k.dog / s.destructive) := by
    calc k.dog = s.destructive * (k.dog / s.destructive) + k.dog % s.destructive :=
        (Nat.div_add_mod k.dog s.destructive).symm
      _ = s.destructive * (k.dog / s.destructive) := by
        rw [k.dog_aligned, Nat.add_zero]
  rcases Nat.lt_trichotomy k.cat k.dog with h | h | h
  · exact Or.inl (multiples_apart _ _ _ hd _ _ hc ho h)
  · exact absurd h k.distinct
  · exact Or.inr (multiples_apart _ _ _ hd _ _ ho hc h)

/-- [hardware.interference]/2 example: `sizeof(together) <= hardware_constructive_interference_size`
holds for the implementation's sizes whenever the structure fits. -/
def togetherFits (s : InterferenceSizes) (sizeofAtomicInt sizeofInt : Nat) : Prop :=
  sizeofAtomicInt + sizeofInt ≤ s.constructive

end CppStd.Support.Part02
