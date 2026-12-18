import CppStd.Containers.Part01.Basic

/-!
# Type-level vocabulary of [container.requirements]

The insertion concepts of [container.alloc.reqmts]/1–2 (they are used by
every earlier requirement, "see below"), the properties of the element and
allocator types the requirements refer to, and the member types of
[container.reqmts]/2–9.
-/

namespace CppStd.Containers.Part01

/-! ## [container.alloc.reqmts]/1–2 -/

/-- [container.alloc.reqmts]/1: except for `array` and `inplace_vector`, all
of the containers defined in [containers], [stacktrace.basic],
[basic.string] and [re.results] are allocator-aware containers. (The flat
container adaptors are adaptors, not containers, and have no
`allocator_type`.) -/
def StdContainer.isAllocatorAware : StdContainer → Bool
  | .array | .inplaceVector => false
  | .flatMap | .flatSet | .flatMultimap | .flatMultiset => false
  | _ => true

#guard !StdContainer.array.isAllocatorAware && !StdContainer.inplaceVector.isAllocatorAware
#guard [StdContainer.vector, .deque, .list, .forwardList, .hive, .map, .unorderedSet,
  .basicString, .basicStacktrace, .matchResults].all (·.isAllocatorAware)

/-- [container.alloc.reqmts]/2: the meaning of the expressions
`allocator_traits<A>::construct(m, p, args)` and
`allocator_traits<A>::destroy(m, p)` ([allocator.traits.members]) for an
allocator type `A`, element type `T`, and argument lists `Args`:
which forms are well-formed, and the value they leave at `*p`. -/
structure ConstructModel (T A Args : Type) where
  /-- `allocator_traits<A>::construct(m, p)` is well-formed. -/
  defaultWF : Prop
  /-- `allocator_traits<A>::construct(m, p, rv)` is well-formed, `rv` an
  rvalue of type `T`. -/
  moveWF : Prop
  /-- `allocator_traits<A>::construct(m, p, v)` is well-formed, `v` an lvalue
  of type `T` or `const T` or an rvalue of type `const T`. -/
  copyWF : Prop
  /-- `allocator_traits<A>::construct(m, p, args)` is well-formed. -/
  argsWF : Args → Prop
  /-- `allocator_traits<A>::destroy(m, p)` is well-formed. -/
  destroyWF : Prop
  /-- The value of `*p` after `construct(m, p)`. -/
  constructDefault : A → T
  /-- `construct(m, p, rv)`: the value of `*p` and the value of `rv`
  afterwards. -/
  constructMove : A → T → T × T
  /-- `construct(m, p, v)`: the value of `*p` and the value of `v`
  afterwards. -/
  constructCopy : A → T → T × T
  /-- The value of `*p` after `construct(m, p, args)`. -/
  constructArgs : A → Args → T
  /-- "The value of ... is equivalent to the value of ...". -/
  equiv : T → T → Prop

namespace ConstructModel
variable {T A Args : Type} (cm : ConstructModel T A Args)

/-- [container.alloc.reqmts]/2: `T` is *Cpp17DefaultInsertable* into `X`:
`allocator_traits<A>::construct(m, p)` is well-formed. -/
def DefaultInsertable : Prop := cm.defaultWF

/-- [container.alloc.reqmts]/2: an element of `X` is *default-inserted* if it
is initialized by evaluation of `allocator_traits<A>::construct(m, p)`. -/
def DefaultInserted (m : A) (e : T) : Prop := e = cm.constructDefault m

/-- [container.alloc.reqmts]/2: `T` is *Cpp17MoveInsertable* into `X`:
`construct(m, p, rv)` is well-formed and afterwards the value of `*p` is
equivalent to the value of `rv` before the evaluation. (Note: `rv` remains
valid; its state is unspecified — nothing is required of the second
component.) -/
def MoveInsertable : Prop :=
  cm.moveWF ∧ ∀ m rv, cm.equiv (cm.constructMove m rv).1 rv

/-- [container.alloc.reqmts]/2: `T` is *Cpp17CopyInsertable* into `X`: in
addition to being *Cpp17MoveInsertable*, `construct(m, p, v)` is well-formed
and afterwards the value of `v` is unchanged and is equivalent to `*p`. -/
def CopyInsertable : Prop :=
  cm.MoveInsertable ∧ cm.copyWF ∧
    ∀ m v, (cm.constructCopy m v).2 = v ∧ cm.equiv v (cm.constructCopy m v).1

/-- [container.alloc.reqmts]/2: `T` is *Cpp17EmplaceConstructible* into `X`
from `args`: `construct(m, p, args)` is well-formed. -/
def EmplaceConstructible (args : Args) : Prop := cm.argsWF args

/-- [container.alloc.reqmts]/2: `T` is *Cpp17Erasable* from `X`:
`allocator_traits<A>::destroy(m, p)` is well-formed. -/
def Erasable : Prop := cm.destroyWF

/-- [container.alloc.reqmts]/2: *Cpp17CopyInsertable* implies
*Cpp17MoveInsertable*. -/
theorem CopyInsertable.moveInsertable (h : cm.CopyInsertable) : cm.MoveInsertable := h.1

/-- [container.alloc.reqmts]/2: a copy-inserted element is equivalent to its
source, and the source is unchanged. -/
theorem CopyInsertable.copy_spec (h : cm.CopyInsertable) (m : A) (v : T) :
    (cm.constructCopy m v).2 = v ∧ cm.equiv v (cm.constructCopy m v).1 := h.2.2 m v

end ConstructModel

/-- [container.alloc.reqmts]/2 (note): the default `construct` of
`std::allocator<T>` calls `::new((void*)p) T(args)`; so for
`allocator<T>` the construct model is given by `T`'s own initialization:
`init` is direct-initialization from `args`, and the `*WF` fields say which
initializations are well-formed. The allocator object is irrelevant (`Unit`:
"no allocator object needs to be created"). -/
def stdAllocatorModel {T Args : Type} (defaultWF moveWF copyWF destroyWF : Prop)
    (argsWF : Args → Prop) (defaultInit : T) (move : T → T × T) (init : Args → T) :
    ConstructModel T Unit Args where
  defaultWF := defaultWF
  moveWF := moveWF
  copyWF := copyWF
  argsWF := argsWF
  destroyWF := destroyWF
  constructDefault := fun _ => defaultInit
  constructMove := fun _ => move
  constructCopy := fun _ v => (v, v)
  constructArgs := fun _ => init
  equiv := Eq

/-- [container.alloc.reqmts]/2: with `std::allocator<T>`, a type whose copy
construction is well-formed and whose move construction transfers the value
is *Cpp17CopyInsertable*. -/
theorem stdAllocatorModel_copyInsertable {T Args : Type} (dWF mWF cWF xWF : Prop)
    (aWF : Args → Prop) (d : T) (move : T → T × T) (init : Args → T)
    (hm : mWF) (hc : cWF) (hmove : ∀ v, (move v).1 = v) :
    (stdAllocatorModel dWF mWF cWF xWF aWF d move init).CopyInsertable := by
  refine ⟨⟨hm, fun _ rv => hmove rv⟩, hc, fun _ v => ⟨rfl, rfl⟩⟩

/-- [container.alloc.reqmts]/2: which allocator the insertion terms are
defined against: `A` itself, or — if `X` is not allocator-aware or is a
specialization of `basic_string` — "as if `A` were `allocator<T>`". -/
def insertionModel {T A Args : Type} (allocatorAware : Bool) (kind : Option StdContainer)
    (cmA : ConstructModel T A Args) (cmStd : ConstructModel T Unit Args) :
    (B : Type) × ConstructModel T B Args :=
  if allocatorAware && kind != some .basicString then ⟨A, cmA⟩ else ⟨Unit, cmStd⟩

/-- [container.alloc.reqmts]/2: for `basic_string` and for containers that
are not allocator-aware the terms are those of `allocator<T>`. -/
theorem insertionModel_basicString {T A Args : Type} (aware : Bool)
    (cmA : ConstructModel T A Args) (cmStd : ConstructModel T Unit Args) :
    insertionModel aware (some .basicString) cmA cmStd = ⟨Unit, cmStd⟩ := by
  simp [insertionModel]

theorem insertionModel_notAware {T A Args : Type} (kind : Option StdContainer)
    (cmA : ConstructModel T A Args) (cmStd : ConstructModel T Unit Args) :
    insertionModel false kind cmA cmStd = ⟨Unit, cmStd⟩ := by
  simp [insertionModel]

/-! ## Requirements on `T` and `A` owned by other subclauses -/

/-- [equalitycomparable] (Table *Cpp17EqualityComparable*): `==` is an
equivalence relation. -/
structure EqualityComparable {T : Type} (eq : T → T → Bool) : Prop where
  refl : ∀ a, eq a a = true
  symm : ∀ a b, eq a b = true → eq b a = true
  trans : ∀ a b c, eq a b = true → eq b c = true → eq a c = true

/-- Named requirements on the element type `T` and allocator type `A` that
are defined in [utility.arg.requirements], [swappable.requirements],
[allocator.requirements] and [concepts], taken as given. -/
structure TypeReqs where
  /-- `T` meets *Cpp17CopyAssignable*. -/
  copyAssignable : Prop
  /-- `T` meets *Cpp17MoveAssignable*. -/
  moveAssignable : Prop
  /-- `T` meets *Cpp17MoveConstructible*. -/
  moveConstructible : Prop
  /-- `T` meets *Cpp17Swappable* ([swappable.requirements]). -/
  swappable : Prop
  /-- `A` meets *Cpp17DefaultConstructible*. -/
  allocDefaultConstructible : Prop
  /-- `A` meets *Cpp17Swappable*. -/
  allocSwappable : Prop
  /-- `T` models `three_way_comparable` ([cmp.concept]). -/
  threeWayComparable : Prop

/-- The members of `allocator_traits<allocator_type>`
([allocator.traits]) that [container.reqmts]/64–65 refer to. -/
structure AllocTraits (A : Type) where
  /-- `select_on_container_copy_construction`. -/
  selectOnCopy : A → A
  /-- `propagate_on_container_copy_assignment::value`. -/
  pocca : Bool
  /-- `propagate_on_container_move_assignment::value`. -/
  pocma : Bool
  /-- `propagate_on_container_swap::value`. -/
  pocs : Bool
  /-- `==` on allocators ([allocator.requirements]). -/
  eq : A → A → Bool
  /-- `A()`, value-initialization of the allocator, when supported. -/
  default : A

/-- Everything about the container type `X`, its element type `T` and
allocator type `A` that the requirements of [container.requirements] are
relative to. -/
structure Env (T A : Type) where
  /-- The types of `args` packs ([sequence.reqmts]/2). -/
  Args : Type
  /-- The allocator type the insertion terms are defined against
  ([container.alloc.reqmts]/2). -/
  InsA : Type
  /-- The insertion terms of [container.alloc.reqmts]/2. -/
  cm : ConstructModel T InsA Args
  /-- `m` with `m == get_allocator()` ([container.alloc.reqmts]/2, note). -/
  insAlloc : A → InsA
  /-- Which standard container `X` is, if any. -/
  kind : Option StdContainer := none
  /-- `==` on `T`. -/
  eq : T → T → Bool
  /-- `<` on `T`. -/
  lt : T → T → Bool
  /-- `<=>` on `T`, if `T` models `three_way_comparable`. -/
  threeWay : Option (T → T → Ordering) := none
  traits : AllocTraits A
  req : TypeReqs
  /-- The iterator category of `X::iterator`. -/
  iterCat : IterCategory

namespace Env
variable {T A : Type} (E : Env T A)

/-- `X` is one of the listed standard containers. -/
def isKind (ks : List StdContainer) : Prop := ∃ k ∈ ks, E.kind = some k

/-- [container.reqmts]/16, /50: `array` and `inplace_vector`, whose move
construction and swap are linear. -/
def isArrayLike : Bool := E.kind == some .array || E.kind == some .inplaceVector

end Env

/-! ## [container.reqmts]/2–9: member types -/

/-- Description of an iterator type ([iterator.requirements]). -/
structure IterType where
  category : IterCategory
  /-- The value type of the iterator. -/
  valueType : CppType
  /-- A constant iterator ([iterator.requirements.general]). -/
  isConstant : Bool
  /-- The difference type of the iterator. -/
  differenceType : Fundamental
  /-- The type models `contiguous_iterator` ([iterator.concept.contiguous]). -/
  modelsContiguous : Bool

/-- [container.reqmts]/2–9: the member types of a container type `X`. -/
structure MemberTypes where
  valueType : CppType
  reference : CppType
  constReference : CppType
  iterator : IterType
  constIterator : IterType
  /-- `X::iterator` is convertible to `X::const_iterator`. -/
  iteratorConvertsToConst : Bool
  differenceType : Fundamental
  sizeType : Fundamental

/-- [container.reqmts]/2–9: the requirements on the member types of a
container `X` containing objects of type `T`. -/
structure MemberTypes.Meets (I : Implementation) (T : CppType) (erasable : Prop)
    (M : MemberTypes) : Prop where
  /-- /2: `X::value_type` is `T`. -/
  valueType : M.valueType = T
  /-- /3: *Preconditions*: `T` is *Cpp17Erasable* from `X`. -/
  erasable : erasable
  /-- /4: `X::reference` is `T&`. -/
  reference : M.reference = .reference .lvalue (.unqual T)
  /-- /5: `X::const_reference` is `const T&`. -/
  constReference : M.constReference = .reference .lvalue (.mk CV.c T)
  /-- /6: `X::iterator` meets the forward iterator requirements with value
  type `T` ... -/
  iterator : IterCategory.forward ≤ M.iterator.category ∧ M.iterator.valueType = T
  /-- /6: ... and is convertible to `X::const_iterator`. -/
  convertible : M.iteratorConvertsToConst = true
  /-- /7: `X::const_iterator` is a constant iterator and a forward iterator
  with value type `T`. -/
  constIterator : M.constIterator.isConstant = true ∧
    IterCategory.forward ≤ M.constIterator.category ∧ M.constIterator.valueType = T
  /-- /8: `X::difference_type` is a signed integer type, identical to the
  difference type of `X::iterator` and `X::const_iterator`. -/
  differenceType : M.differenceType.isSignedInteger = true ∧
    M.iterator.differenceType = M.differenceType ∧
    M.constIterator.differenceType = M.differenceType
  /-- /9: `X::size_type` is an unsigned integer type that can represent any
  non-negative value of `X::difference_type`. -/
  sizeType : M.sizeType.isUnsignedInteger = true ∧
    ∀ v : Int, 0 ≤ v → I.representable M.differenceType v → I.representable M.sizeType v

/-- [container.reqmts]/9: the usual choice — `size_type` is the unsigned
type corresponding to a standard signed `difference_type` — satisfies the
representability requirement. -/
theorem sizeType_toUnsigned_represents (I : Implementation) (d : Fundamental)
    (hd : d.isStandardSigned = true) (v : Int) (h0 : 0 ≤ v) (hv : I.representable d v) :
    I.representable d.toUnsigned v := by
  have hw := I.width_unsigned d
  have key : ∀ w : Nat, v < 2 ^ (w - 1) → v < 2 ^ w := by
    intro w h
    have h1 : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le w 1)
    have h2 : ((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := Int.ofNat_le.mpr h1
    simp only [Int.natCast_pow] at h2
    exact Int.lt_of_lt_of_le h h2
  cases d <;> simp [Fundamental.isStandardSigned] at hd <;>
    simp [Implementation.representable, Implementation.isSigned, Fundamental.isSignedInteger,
      Fundamental.isStandardSigned, Fundamental.toUnsigned] at hv ⊢ <;>
    simp [Fundamental.toUnsigned] at hw <;>
    (rw [hw]; exact ⟨h0, key _ hv.2⟩)

/-- [container.reqmts]/68: a *contiguous container* is a container whose
member types `iterator` and `const_iterator` meet the
*Cpp17RandomAccessIterator* requirements and model `contiguous_iterator`. -/
def MemberTypes.IsContiguousContainer (M : MemberTypes) : Prop :=
  IterCategory.randomAccess ≤ M.iterator.category ∧ M.iterator.modelsContiguous = true ∧
  IterCategory.randomAccess ≤ M.constIterator.category ∧ M.constIterator.modelsContiguous = true

instance (M : MemberTypes) : Decidable M.IsContiguousContainer :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end CppStd.Containers.Part01
