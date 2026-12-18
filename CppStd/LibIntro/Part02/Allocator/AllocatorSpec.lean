import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.ArgRequirements
import CppStd.LibIntro.Part02.NullablePointer
import CppStd.LibIntro.Part02.Allocator.Heap

/-!
# [allocator.requirements.general] Allocator requirements: member types and operations

Each `itemdecl` of the subclause is a group of fields of `AllocatorSpec`; the
`result`, `ensures`, `returns`, `effects`, `throws` and `remarks`
(default) paragraphs are the corresponding fields. The memory the allocator
manages is the heap model of `Heap.lean`; `XX::pointer` values carry an
address into it.
-/

namespace CppStd.LibIntro.Part02.Allocator

/-- [allocator.requirements.general]/2: how the value `p` passed to
`deallocate` was obtained. -/
inductive AllocationOrigin where
  /-- Obtained from `a.allocate(n)` with first argument `n`. -/
  | fromAllocate (n : Nat)
  /-- Obtained from `a.allocate_at_least(req)`, which returned
  `{ret.ptr, ret.count}`. -/
  | fromAllocateAtLeast (req retPtr retCount : Nat)
  deriving Repr, DecidableEq

/-- `a.deallocate(p, n)` [expects]: the precondition on `p` and `n` in terms of
how `p` was obtained. -/
def deallocationPrecondition (o : AllocationOrigin) (addr : Nat) (n : Nat) : Prop :=
  match o with
  | .fromAllocate n₀ => n = n₀
  | .fromAllocateAtLeast req retPtr retCount => addr = retPtr ∧ req ≤ n ∧ n ≤ retCount

/-- [allocator.requirements.general]/1–3 and the `itemdecl`s: an allocator class
`X` for `T`, with `Y` the corresponding allocator class for `U`. -/
structure AllocatorSpec (T U X Y RawPtr V Exc : Type) [Inhabited X] (value : X → V) (E : Equiv V)
    (Req : V → Prop) where
  /-- `typename X::pointer`: default `T*` (modelled by `RawPtr`). -/
  pointer : Type
  pointerSupplied : Bool
  pointerDefault : pointerSupplied = false → pointer = RawPtr
  /-- `typename X::const_pointer`. -/
  constPointer : Type
  constPointerSupplied : Bool
  /-- `XX::pointer` is convertible to `XX::const_pointer`. -/
  toConstPointer : pointer → constPointer
  /-- Default: `pointer_traits<XX::pointer>::rebind<const T>`, modelled by the
  parameter `rebindConstT`. -/
  rebindConstT : Type
  constPointerDefault : constPointerSupplied = false → constPointer = rebindConstT
  /-- `typename X::void_pointer`, `typename Y::void_pointer`: the same type. -/
  voidPointer : Type
  voidPointerSupplied : Bool
  /-- `XX::pointer` is convertible to `XX::void_pointer`. -/
  toVoidPointer : pointer → voidPointer
  /-- Default: `pointer_traits<XX::pointer>::rebind<void>`. -/
  rebindVoid : Type
  voidPointerDefault : voidPointerSupplied = false → voidPointer = rebindVoid
  /-- `typename X::const_void_pointer`, `typename Y::const_void_pointer`. -/
  constVoidPointer : Type
  constVoidPointerSupplied : Bool
  /-- `XX::pointer`, `XX::const_pointer` and `XX::void_pointer` are convertible
  to `XX::const_void_pointer`. -/
  pointerToConstVoid : pointer → constVoidPointer
  constPointerToConstVoid : constPointer → constVoidPointer
  voidPointerToConstVoid : voidPointer → constVoidPointer
  /-- Default: `pointer_traits<XX::pointer>::rebind<const void>`. -/
  rebindConstVoid : Type
  constVoidPointerDefault : constVoidPointerSupplied = false → constVoidPointer = rebindConstVoid
  /-- `typename X::value_type`: identical to `T`. -/
  valueType : Type
  valueTypeIsT : valueType = T
  /-- Equality `px1 == px2` on `XX::const_pointer`. -/
  eqConstPointer : constPointer → constPointer → Bool
  eqConstPointer_equiv : IsEquivalence eqConstPointer
  /-- Equality on `XX::const_void_pointer`. -/
  eqConstVoidPointer : constVoidPointer → constVoidPointer → Bool
  eqConstVoidPointer_equiv : IsEquivalence eqConstVoidPointer
  /-- `p1 == p2`: comparison of pointers, through `const_pointer`. -/
  eqPointer : pointer → pointer → Bool
  eqPointer_def : ∀ p q, eqPointer p q = eqConstPointer (toConstPointer p) (toConstPointer q)
  /-- `w1 == w2`: comparison of void pointers, through `const_void_pointer`. -/
  eqVoidPointer : voidPointer → voidPointer → Bool
  eqVoidPointer_def : ∀ w₁ w₂, eqVoidPointer w₁ w₂ =
      eqConstVoidPointer (voidPointerToConstVoid w₁) (voidPointerToConstVoid w₂)
  /-- `typename X::size_type`: an unsigned integer type that can represent the
  size of the largest object in the allocation model; modelled by `Nat`, which
  represents every size (see `sizeTypeRepresentsAll`). -/
  sizeType : Type
  sizeTypeIsNat : sizeType = Nat
  /-- `typename X::difference_type`: a signed integer type that can represent
  the difference between any two pointers in the allocation model. -/
  differenceType : Type
  /-- Difference of two pointers. -/
  diff : pointer → pointer → differenceType
  /-- `typename X::rebind<U>::other`: `Y`; for all `U` (including `T`),
  `YY::rebind_alloc<T>` is `X`. -/
  rebind : (W : Type) → Type
  rebindU : rebind U = Y
  rebindT : rebind T = X
  /-- `YY::rebind_alloc<T>(b)` converts an allocator for `U` to one for `T`. -/
  rebindAllocT : Y → X
  /-- `X::rebind<U>(a)`: converts an allocator for `T` to one for `U`. -/
  rebindAllocU : X → Y
  rebindRoundTrip : ∀ b, rebindAllocU (rebindAllocT b) = b
  /-- If the allocator is `SomeAllocator<T, Args>` without a `rebind` member
  template, the default is `SomeAllocator<U, Args>`; no default otherwise. -/
  rebindDefault : Bool
  /-- Address of a pointer's object in the heap. -/
  addr : pointer → Nat
  /-- `*p`: result `T&`; the value at the pointer's address. -/
  deref : pointer → T
  /-- `*q`: result `const T&`. -/
  derefConst : constPointer → T
  /-- `*q` refers to the same object as `*p`. -/
  derefConst_deref : ∀ p, derefConst (toConstPointer p) = deref p
  /-- `p->m` and `q->m`: result is the type of `T::m`, here `M` for the member
  `m : T → M`. -/
  M : Type
  member : T → M
  /-- `p->m`. -/
  arrow : pointer → M
  /-- `(*p).m` is well-formed and `p->m` is equivalent to it. -/
  arrow_def : ∀ p, arrow p = member (deref p)
  /-- `q->m`. -/
  arrowConst : constPointer → M
  arrowConst_def : ∀ q, arrowConst q = member (derefConst q)
  /-- `static_cast<XX::pointer>(w)`. -/
  castFromVoid : voidPointer → pointer
  /-- Ensures `static_cast<XX::pointer>(w) == p` for `w` converted from `p`. -/
  castFromVoid_roundtrip : ∀ p, castFromVoid (toVoidPointer p) = p
  /-- `static_cast<XX::const_pointer>(x)`. -/
  castFromConstVoid : constVoidPointer → constPointer
  /-- Ensures `static_cast<XX::const_pointer>(x) == q` for `x` converted from
  `q`, and likewise for `x` converted from `w`. -/
  castFromConstVoid_roundtrip_q : ∀ q, castFromConstVoid (constPointerToConstVoid q) = q
  castFromConstVoid_roundtrip_w : ∀ p,
      castFromConstVoid (voidPointerToConstVoid (toVoidPointer p)) = toConstPointer p
  /-- `pointer_traits<XX::pointer>::pointer_to(r)`. -/
  pointerTo : T → pointer
  /-- Ensures: same as `p` (`*p` is `r`). -/
  pointerTo_deref : ∀ p, pointerTo (deref p) = p
  /-- `a.allocate(n)`: may throw (modelled by `Option`). -/
  allocate : X → Nat → Heap T → Option (pointer × Heap T)
  /-- Effects: memory is allocated for an array of `n` `T` and such an object is
  created, but array elements are not constructed; the storage was free before. -/
  allocate_effects : ∀ a n h p h', n ≠ 0 → allocate a n h = some (p, h') →
      h'.IsRawArray (addr p) n ∧ h.IsFreeRange (addr p) n
  /-- `a.allocate(n, y)`: effects same as `a.allocate(n)`; the use of `y` is
  unspecified. Default: `a.allocate(n)`. -/
  allocateHint : X → Nat → constVoidPointer → Heap T → Option (pointer × Heap T)
  allocateHint_effects : ∀ a n y h p h', n ≠ 0 → allocateHint a n y h = some (p, h') →
      h'.IsRawArray (addr p) n ∧ h.IsFreeRange (addr p) n
  allocateHintDefaulted : Bool
  allocateHint_default : allocateHintDefaulted = true → ∀ a n y h, allocateHint a n y h = allocate a n h
  /-- `a.allocate_atLeast(n)`: returns `{ptr, count}` with `count ≥ n`; may throw. -/
  allocateAtLeast : X → Nat → Heap T → Option (pointer × Nat × Heap T)
  allocateAtLeast_effects : ∀ a n h p c h', allocateAtLeast a n h = some (p, c, h') → n ≠ 0 →
      n ≤ c ∧ h'.IsRawArray (addr p) c ∧ h.IsFreeRange (addr p) c
  /-- Remarks: default `{a.allocate(n), n}`. -/
  allocateAtLeastDefaulted : Bool
  allocateAtLeast_default : allocateAtLeastDefaulted = true → ∀ a n h,
      allocateAtLeast a n h = (allocate a n h).map (fun q => (q.1, n, q.2))
  /-- `a.deallocate(p, n)`: throws nothing (a total function). -/
  deallocate : X → pointer → Nat → Heap T → Heap T
  /-- Effects: the storage is released. -/
  deallocate_effects : ∀ a p n h, h.IsRawArray (addr p) n →
      (deallocate a p n h).IsFreeRange (addr p) n
  /-- The precondition of `deallocate` ([expects]): `p` was obtained as described
  by the origin, with the matching `n`, and has not been invalidated by an
  intervening call to `deallocate`. -/
  deallocate_precondition (a : X) (o : AllocationOrigin) (p : pointer) (n : Nat) (h : Heap T) : Prop :=
    deallocationPrecondition o (addr p) n ∧ h.IsRawArray (addr p) 1
  /-- `a.max_size()`: the largest value `n` that can meaningfully be passed to
  `a.allocate(n)`. -/
  maxSize : X → Nat
  /-- Default: `numeric_limits<size_type>::max() / sizeof(value_type)`. -/
  sizeTypeMax : Nat
  sizeofValue : Nat
  sizeofValue_pos : 0 < sizeofValue
  maxSizeDefaulted : Bool
  maxSize_default : maxSizeDefaulted = true → ∀ a, maxSize a = sizeTypeMax / sizeofValue
  /-- `a1 == a2`: `true` only if storage allocated from each can be
  deallocated via the other. -/
  eqAlloc : X → X → Bool
  canDeallocateVia : X → X → Prop
  eqAlloc_means : ∀ a₁ a₂, eqAlloc a₁ a₂ = true → canDeallocateVia a₁ a₂ ∧ canDeallocateVia a₂ a₁
  /-- Remarks: `operator==` is reflexive, symmetric and transitive. -/
  eqAlloc_equiv : IsEquivalence eqAlloc
  /-- `a == b`: `a == YY::rebind_alloc<T>(b)`. -/
  eqAllocCross : X → Y → Bool
  eqAllocCross_def : ∀ a b, eqAllocCross a b = eqAlloc a (rebindAllocT b)
  /-- `X u(a)` / `X u = a`: throws nothing; ensures `u == a`. -/
  copyCtor : X → X
  copyCtor_post : ∀ a, eqAlloc (copyCtor a) a = true
  /-- `X u(b)`: ensures `Y(u) == b` and `u == X(b)`; throws nothing. -/
  ctorFromY : Y → X
  ctorFromY_post : ∀ b, eqAllocCross (ctorFromY b) b = true ∧ eqAlloc (ctorFromY b) (ctorFromY b) = true
  /-- `X u(std::move(a))`: the value of `a` is unchanged and is equal to `u`;
  throws nothing. -/
  moveCtor : X → X × X
  moveCtor_post : ∀ a, eqAlloc (moveCtor a).1 a = true ∧ eqAlloc (moveCtor a).2 a = true
  /-- `X u(std::move(b))`: `u` is equal to the prior value of `X(b)`; throws
  nothing. -/
  moveCtorFromY : Y → X × Y
  moveCtorFromY_post : ∀ b, eqAlloc (moveCtorFromY b).1 (ctorFromY (moveCtorFromY b).2) = true ∧
      eqAlloc (moveCtorFromY b).1 (ctorFromY b) = true
  /-- `a.construct(c, args...)`: constructs an object of type `C` (here `T`) at
  `c`. Default: `construct_at(c, std::forward<Args>(args)...)`. -/
  construct : X → Nat → T → Heap T → Heap T
  construct_effects : ∀ a c v h, construct a c v h = constructAt h c v
  constructDefaulted : Bool
  /-- `a.destroy(c)`: destroys the object at `c`. Default: `destroy_at(c)`. -/
  destroy : X → Nat → Heap T → Heap T
  destroy_effects : ∀ a c h, destroy a c h = destroyAt h c
  destroyDefaulted : Bool
  /-- `a.select_on_container_copy_construction()`: typically returns `a` or
  `X()`; default `return a;`. -/
  selectOnCopy : X → X
  selectOnCopyDefaulted : Bool
  selectOnCopy_default : selectOnCopyDefaulted = true → ∀ a, selectOnCopy a = a
  /-- `typename X::propagate_on_container_copy_assignment`: `true` only if an
  allocator of type `X` should be copied when the client container is
  copy-assigned; if so, `X` meets `CopyAssignable` and the copy operation shall
  not throw exceptions. -/
  propagateCopy : Bool
  propagateCopy_implies : propagateCopy = true → Nonempty (CopyAssignable X V value E)
  propagateCopyDefaulted : Bool
  propagateCopy_default : propagateCopyDefaulted = true → propagateCopy = false
  /-- `typename X::propagate_on_container_move_assignment`; if `true`, `X` meets
  `MoveAssignable` and the move operation shall not throw exceptions. -/
  propagateMove : Bool
  propagateMove_implies : propagateMove = true → Nonempty (MoveAssignable X V value E)
  propagateMoveDefaulted : Bool
  propagateMove_default : propagateMoveDefaulted = true → propagateMove = false
  /-- `typename X::propagate_on_container_swap`; if `true`, `X` meets `Swappable`
  and the swap operation shall not throw exceptions. -/
  propagateSwap : Bool
  propagateSwap_implies : propagateSwap = true →
      ∀ (adl : AdlLookup) (cs : List SwapCandidate) (sem : SwapSemantics),
        (∃ c : SwapContext adl, c.candidates = cs) → MeetsSwappable cs sem value
  propagateSwapDefaulted : Bool
  propagateSwap_default : propagateSwapDefaulted = true → propagateSwap = false
  /-- `typename X::is_always_equal`: `true` only if `a1 == a2` is guaranteed for
  any two values of `X`. Default: `is_empty<X>::type`. -/
  isAlwaysEqual : Bool
  isAlwaysEqual_means : isAlwaysEqual = true → ∀ a₁ a₂, eqAlloc a₁ a₂ = true
  isAlwaysEqualDefaulted : Bool
  isEmpty : Bool
  isAlwaysEqual_default : isAlwaysEqualDefaulted = true → isAlwaysEqual = isEmpty

/-- `Nat` (the model of `size_type`) represents the size of every object. -/
theorem sizeTypeRepresentsAll (n : Nat) : ∃ m : Nat, m = n := ⟨n, rfl⟩

/-- `a != b` is `!(a == b)`. -/
def AllocatorSpec.neAlloc {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (a b : X) : Bool :=
  !A.eqAlloc a b

/-- `a != b` (cross-type) is `!(a == b)`. -/
def AllocatorSpec.neAllocCross {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (a : X) (b : Y) : Bool :=
  !A.eqAllocCross a b

/-- Remarks on `a1 == a2`: equality of allocators is reflexive, symmetric and
transitive. -/
theorem AllocatorSpec.eqAlloc_refl {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (a : X) :
    A.eqAlloc a a = true := A.eqAlloc_equiv.refl a

/-- [allocator.requirements.general]/35: `a == b` is symmetric. -/
theorem AllocatorSpec.eqAlloc_symm {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) {a b : X}
    (h : A.eqAlloc a b = true) : A.eqAlloc b a = true := A.eqAlloc_equiv.symm h

/-- [allocator.requirements.general]/35: `a == b` is transitive. -/
theorem AllocatorSpec.eqAlloc_trans {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V} {E : Equiv V}
    {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) {a b c : X}
    (h₁ : A.eqAlloc a b = true) (h₂ : A.eqAlloc b c = true) : A.eqAlloc a c = true :=
  A.eqAlloc_equiv.trans h₁ h₂

/-- If `is_always_equal` is `true`, all allocators compare equal, hence
`a1 == a2` is `true` for any two values. -/
theorem AllocatorSpec.isAlwaysEqual_all {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V}
    {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req)
    (h : A.isAlwaysEqual = true) (a₁ a₂ : X) : A.eqAlloc a₁ a₂ = true :=
  A.isAlwaysEqual_means h a₁ a₂

/-- Cross-type equality is reflexive after rebind. -/
theorem AllocatorSpec.eqAllocCross_rebind_self {T U X Y RawPtr V Exc : Type} [Inhabited X] {value : X → V}
    {E : Equiv V} {Req : V → Prop} (A : AllocatorSpec T U X Y RawPtr V Exc value E Req) (b : Y) :
    A.eqAllocCross (A.rebindAllocT b) b = true := by
  rw [A.eqAllocCross_def]; exact A.eqAlloc_refl _

end CppStd.LibIntro.Part02.Allocator
