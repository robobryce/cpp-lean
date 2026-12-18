import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.ArgRequirements
import CppStd.LibIntro.Part02.Swappable
import CppStd.LibIntro.Part02.NullablePointer
import CppStd.LibIntro.Part02.Allocator.Heap
import CppStd.LibIntro.Part02.Allocator.AllocatorSpec

/-!
# [allocator.requirements.general]: overall requirements, example and
`simple-allocator`; [allocator.requirements.completeness]
-/

namespace CppStd.LibIntro.Part02.Allocator

/-- The four pointer types of an allocator. -/
inductive PointerKind where
  | pointer | constPointer | voidPointer | constVoidPointer
  deriving Repr, DecidableEq

/-- The operations of [allocator.requirements.general] that "shall not exit
via an exception" on the pointer types. -/
inductive PointerOperation where
  /-- A constructor of a pointer type. -/
  | constructor (k : PointerKind)
  /-- A comparison operator function. -/
  | comparison (k : PointerKind)
  /-- A copy operation. -/
  | copy (k : PointerKind)
  /-- A move operation. -/
  | move (k : PointerKind)
  /-- A swap operation. -/
  | swap (k : PointerKind)
  deriving Repr, DecidableEq

/-- Any of the four pointer types of an allocator. -/
inductive AnyPointer (P CP VP CVP : Type) where
  /-- `XX::pointer`. -/
  | p : P → AnyPointer P CP VP CVP
  /-- `XX::const_pointer`. -/
  | cp : CP → AnyPointer P CP VP CVP
  /-- `XX::void_pointer`. -/
  | vp : VP → AnyPointer P CP VP CVP
  /-- `XX::const_void_pointer`. -/
  | cvp : CVP → AnyPointer P CP VP CVP

/-- Minimal form of `RandomAccessIterator` ([random.access.iterators], owned
by [iterator.requirements.random.access]): addition of a difference and the
ordering operations, all in terms of the difference type. -/
structure RandomAccessIteratorOps (P : Type) where
  /-- `p + n`. -/
  add : P → Int → P
  /-- `p - q`. -/
  diff : P → P → Int
  /-- `p < q`. -/
  lt : P → P → Bool
  /-- `p <= q`. -/
  le : P → P → Bool
  /-- `p > q`. -/
  gt : P → P → Bool
  /-- `p >= q`. -/
  ge : P → P → Bool
  /-- The ordering operations agree with the sign of `p - q`. -/
  lt_iff : ∀ p q, lt p q = true ↔ diff p q < 0
  le_iff : ∀ p q, le p q = true ↔ diff p q ≤ 0
  gt_iff : ∀ p q, gt p q = true ↔ 0 < diff p q
  ge_iff : ∀ p q, ge p q = true ↔ 0 ≤ diff p q

/-- [allocator.requirements.general], paragraphs after the `itemdecl`s: the
remaining requirements on an allocator type `X`. -/
structure AllocatorRequirements (T U X Y RawPtr V PV Exc : Type) [Inhabited X]
    (value : X → V) (E : Equiv V) (Req : V → Prop) (adl : AdlLookup)
    (spec : AllocatorSpec T U X Y RawPtr V Exc value E Req) [Inhabited spec.pointer] [Inhabited spec.constPointer]
    [Inhabited spec.voidPointer] [Inhabited spec.constVoidPointer]
    (pval : spec.pointer → PV) (cpval : spec.constPointer → PV) (vpval : spec.voidPointer → PV)
    (cvpval : spec.constVoidPointer → PV) (PE : Equiv PV) (PReq : PV → Prop) where
  /-- An allocator type `X` shall meet the `CopyConstructible` requirements. -/
  copyConstructible : CopyConstructible X V value E Req
  /-- `XX::pointer`, `XX::const_pointer`, `XX::void_pointer` and
  `XX::const_void_pointer` shall meet the `NullablePointer` requirements. -/
  pointerNullable : NullablePointer spec.pointer PV Exc adl pval PE PReq
  constPointerNullable : NullablePointer spec.constPointer PV Exc adl cpval PE PReq
  voidPointerNullable : NullablePointer spec.voidPointer PV Exc adl vpval PE PReq
  constVoidPointerNullable : NullablePointer spec.constVoidPointer PV Exc adl cvpval PE PReq
  /-- How the operations on pointer types exit. -/
  exits : PointerOperation → Option Exc
  /-- No constructor, comparison operator function, copy operation, move
  operation, or swap operation on the pointer types shall exit via an exception. -/
  noExit : ∀ op, exits op = none
  /-- `XX::pointer` and `XX::const_pointer` meet the `RandomAccessIterator`
  requirements. -/
  pointerIterator : RandomAccessIteratorOps spec.pointer
  constPointerIterator : RandomAccessIteratorOps spec.constPointer
  /-- When `p` and `p + n` are dereferenceable pointer values for some integral
  value `n`, `addressof(*(p + n)) == addressof(*p) + n` is `true`. -/
  addressofLaw : ∀ (p : spec.pointer) (n : Int), 0 ≤ (spec.addr p : Int) + n →
      (spec.addr (pointerIterator.add p n) : Int) = (spec.addr p : Int) + n
  /-- An allocator may constrain the types on which it can be instantiated and
  the arguments for which its `construct` or `destroy` members may be called. -/
  instantiableFor : Type → Prop
  constructibleFor : Type → Prop
  /-- The alignment associated with a type ([basic.align]). -/
  alignOf : Type → Nat
  /-- The alignments the allocator supports. -/
  supportsAlignment : Nat → Bool
  /-- Whether an instantiation of the allocator for a type succeeded. -/
  instantiate : Type → Conformance
  /-- Instantiation is guaranteed for a type the allocator can be used with
  whose alignment it supports; for other types it may fail. -/
  instantiationGuaranteed : ∀ W : Type,
      instantiableFor W → supportsAlignment (alignOf W) = true → instantiate W = .wellFormed
  /-- The allocator may silently ignore the requested alignment. -/
  ignoresAlignment : Bool
  /-- `allocate` for a type whose alignment is not supported can fail by
  throwing an object of type `bad_alloc`. -/
  badAlloc : Exc
  /-- Exceptions `allocate` may throw. -/
  allocateExceptions : List Exc
  badAllocAllowed : badAlloc ∈ allocateExceptions

/-! ### Equivalently-valued pointer values and replacement in comparisons -/

/-- [allocator.requirements.general]: two pointer values `x1` and `x2` (of
possibly different pointer types) are *equivalently-valued* if and only if
both can be explicitly converted to `px1` and `px2` of type `XX::const_pointer`
using only the four pointer types, and `px1 == px2` is `true`. -/
def EquivalentlyValued {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req)
    (x₁ x₂ : AnyPointer A.pointer A.constPointer A.voidPointer A.constVoidPointer) : Prop :=
  let toCP : AnyPointer A.pointer A.constPointer A.voidPointer A.constVoidPointer → A.constPointer :=
    fun x => match x with
      | .p p => A.toConstPointer p
      | .cp q => q
      | .vp w => A.castFromConstVoid (A.voidPointerToConstVoid w)
      | .cvp x => A.castFromConstVoid x
  A.eqConstPointer (toCP x₁) (toCP x₂) = true

/-- If `r` is an equivalence and `b` and `c` are `r`-equivalent, `r a b` and
`r a c` are equal. -/
theorem IsEquivalence.congr {α : Type} {r : α → α → Bool} (h : IsEquivalence r) {a b c : α}
    (hbc : r b c = true) : r a b = r a c := by
  cases hb : r a b with
  | true =>
    cases hc : r a c with
    | true => rfl
    | false => exact absurd (h.trans hb hbc) (by rw [hc]; simp)
  | false =>
    cases hc : r a c with
    | false => rfl
    | true => exact absurd (h.trans hc (h.symm hbc)) (by rw [hb]; simp)

/-- `w1 == w2` and `w1 != w2`: either or both operands may be replaced by an
equivalently-valued `const_void_pointer` with no change in the result. -/
theorem eqVoidPointer_replace {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req)
    {w₁ w₂ : A.voidPointer} {x : A.constVoidPointer}
    (h : A.eqConstVoidPointer (A.voidPointerToConstVoid w₂) x = true) :
    A.eqVoidPointer w₁ w₂ = A.eqConstVoidPointer (A.voidPointerToConstVoid w₁) x := by
  rw [A.eqVoidPointer_def]
  exact IsEquivalence.congr A.eqConstVoidPointer_equiv h

/-- `p1 == p2` and `p1 != p2`: either or both operands may be replaced by an
equivalently-valued `const_pointer` with no change in the result. -/
theorem eqPointer_replace {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req)
    {p₁ p₂ : A.pointer} {q : A.constPointer}
    (h : A.eqConstPointer (A.toConstPointer p₂) q = true) :
    A.eqPointer p₁ p₂ = A.eqConstPointer (A.toConstPointer p₁) q := by
  rw [A.eqPointer_def]
  exact IsEquivalence.congr A.eqConstPointer_equiv h

/-- `p1 != p2` is `!(p1 == p2)`. -/
def nePointer {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop}
    (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (p₁ p₂ : A.pointer) : Bool := !A.eqPointer p₁ p₂

/-- `w1 != w2` is `!(w1 == w2)`. -/
def neVoidPointer {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop}
    (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (w₁ w₂ : A.voidPointer) : Bool :=
  !A.eqVoidPointer w₁ w₂

/-- The ordering expressions `p1 < p2`, `p1 <= p2`, `p1 > p2`, `p1 >= p2` and
`p1 - p2` on pointers are those of the `RandomAccessIterator` operations on the
operands' `const_pointer` images. -/
def ptrLt {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (I : RandomAccessIteratorOps A.constPointer)
    (p q : A.pointer) : Bool := I.lt (A.toConstPointer p) (A.toConstPointer q)
/-- Pointer comparison `<=` on the model pointer ([allocator.requirements.general]). -/
def ptrLe {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (I : RandomAccessIteratorOps A.constPointer)
    (p q : A.pointer) : Bool := I.le (A.toConstPointer p) (A.toConstPointer q)
/-- Pointer comparison `>` on the model pointer ([allocator.requirements.general]). -/
def ptrGt {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (I : RandomAccessIteratorOps A.constPointer)
    (p q : A.pointer) : Bool := I.gt (A.toConstPointer p) (A.toConstPointer q)
/-- Pointer comparison `>=` on the model pointer ([allocator.requirements.general]). -/
def ptrGe {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (I : RandomAccessIteratorOps A.constPointer)
    (p q : A.pointer) : Bool := I.ge (A.toConstPointer p) (A.toConstPointer q)
/-- Pointer difference on the model pointer ([allocator.requirements.general]). -/
def ptrSub {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (I : RandomAccessIteratorOps A.constPointer)
    (p q : A.pointer) : Int := I.diff (A.toConstPointer p) (A.toConstPointer q)

/-- Replacing an operand of a pointer ordering expression by a `const_pointer`
that is its own conversion leaves the result unchanged. -/
theorem ptr_replace {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req)
    {I : RandomAccessIteratorOps A.constPointer}
    (p q : A.pointer) (x : A.constPointer) (h : A.toConstPointer q = x) :
    ptrLt A I p q = I.lt (A.toConstPointer p) x ∧ ptrLe A I p q = I.le (A.toConstPointer p) x ∧
      ptrGt A I p q = I.gt (A.toConstPointer p) x ∧ ptrGe A I p q = I.ge (A.toConstPointer p) x ∧
      ptrSub A I p q = I.diff (A.toConstPointer p) x := by
  simp [ptrLt, ptrLe, ptrGt, ptrGe, ptrSub, h]

/-! ## [allocator.requirements.general]: the `SimpleAllocator` example and `simple-allocator` -/

/-- The exposition-only concept `simple-allocator`: the minimal requirements on
an `Alloc` type. -/
structure ModelsSimpleAllocator (Alloc P T : Type) (V Exc : Type) [Inhabited P] [Inhabited Alloc]
    (value : Alloc → V) (E : Equiv V) (Req : V → Prop)
    -- `alloc.allocate(n)`, `alloc.deallocate(p, n)` and the address of a pointer
    (allocate : Alloc → Nat → Heap T → Option (P × Heap T))
    (deallocate : Alloc → P → Nat → Heap T → Heap T)
    (addr : P → Nat) where
  /-- `Alloc::value_type` is `T`; `*alloc.allocate(n)` has type `value_type&`. -/
  deref : P → T
  deallocate_valid : ∀ a n h p h', allocate a n h = some (p, h') →
      deallocationPrecondition (.fromAllocate n) (addr p) n ∧ h'.IsRawArray (addr p) n
  /-- `copy_constructible<Alloc>`. -/
  copyConstructible : CopyConstructible Alloc V value E Req
  /-- `equality_comparable<Alloc>`. -/
  equalityComparable : EqualityComparable Alloc

/-- `T* allocate(std::size_t n)`: allocates at the end of the heap. -/
def simpleAllocate (T : Type) (n : Nat) (h : Heap T) : Option (Nat × Heap T) :=
  some (h.length, allocateRaw h h.length n)

/-- `void deallocate(T* p, std::size_t n)`. -/
def simpleDeallocate (T : Type) (p n : Nat) (h : Heap T) : Heap T := deallocateRaw h p n

/-- The allocator class template `SimpleAllocator` of the example. -/
structure SimpleAllocator (T : Type) where
  allocate : Nat → Heap T → Option (Nat × Heap T) := simpleAllocate T
  deallocate : Nat → Nat → Heap T → Heap T := simpleDeallocate T

/-- A simple allocator with empty model. -/
instance (T : Type) : Inhabited (SimpleAllocator T) := ⟨{}⟩

/-- `SimpleAllocator<T>` models `simple-allocator`. -/
def simpleAllocatorModels (T : Type) [Inhabited T] : ModelsSimpleAllocator (SimpleAllocator T) Nat T Unit Unit
    (fun _ => ()) unitEquiv (fun _ => True) (fun _ => simpleAllocate T) (fun _ => simpleDeallocate T) id where
  deref _ := default
  deallocate_valid := by
    intro a n h p h' hp
    rw [simpleAllocate] at hp
    cases hp
    exact ⟨rfl, isRawArray_allocateRaw h h.length n (Nat.le_refl _)⟩
  copyConstructible :=
    { copyConstruct v := (v, v), copyConstruct_post v := ⟨unitEquiv.refl (), rfl⟩
      copyPrvalue v := (v, v), copyPrvalue_post v := ⟨unitEquiv.refl (), rfl⟩ }
  equalityComparable :=
    { Ret := Bool, eq _ _ := true, booleanTestable := ⟨id⟩
      isEquivalence := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ }

-- Example: `SimpleAllocator` allocates at the end of the heap and deallocation
-- frees exactly the allocated range.
#guard (simpleAllocate Nat 2 [] : Option (Nat × Heap Nat)) == some (0, [Slot.raw, Slot.raw])
#guard (simpleAllocate Nat 2 []).map (·.1) == some 0

/-! ## [allocator.requirements.completeness] Allocator completeness requirements -/

/-- [allocator.requirements.completeness]/1: `X` additionally meets the allocator
completeness requirements if, whether or not `T` is complete, `X` is a
complete type and all the member types of `allocator_traits<X>` other than
`value_type` are complete types. `isComplete` is completeness of a type
([term.incomplete.type], owned by [basic.defs]). -/
structure AllocatorCompleteness (T X : Type) (isComplete : Type → Prop) where
  /-- Whether `T` is complete; the requirements hold regardless. -/
  TComplete : Bool
  /-- `X` is a complete type. -/
  XComplete : isComplete X
  /-- The member types of `allocator_traits<X>` other than `value_type`. -/
  memberTypes : List Type
  /-- All of them are complete types. -/
  membersComplete : ∀ M ∈ memberTypes, isComplete M

end CppStd.LibIntro.Part02.Allocator
