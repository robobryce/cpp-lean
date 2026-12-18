import CppStd.Containers.Part05.ListOps

/-!
# [vector] Class template `vector` — overview, constructors, capacity, data,
modifiers, erasure

The abstract state of a `vector<T, Allocator>` object is the sequence of its
element values, the capacity of its storage, an identity ("storage tag") of the
allocated array, and its allocator. Iterators are modelled as pairs of a
storage tag and an index; an iterator is valid in a vector when the tags agree
and the index is at most the size. Reallocation installs a fresh storage tag,
so every iterator, pointer and reference to the old array is invalidated.
-/

namespace CppStd.Containers.Part05

open List

/-! ## [vector.overview] Overview -/

/-- [vector.overview]/1: the abstract state of a `vector<T, Allocator>`: a
sequence of elements stored contiguously in an array of bounded capacity,
identified by a storage tag, and the allocator. -/
structure VectorC (α A : Type) where
  /-- The elements, in sequence order. -/
  elems : List α
  /-- `capacity()`: the number of elements the current array can hold. -/
  capacity : Nat
  /-- The identity of the current array; changed by every reallocation. -/
  storage : Nat
  /-- The allocator (`get_allocator()`). -/
  alloc : A
  deriving Repr

/-- [vector.overview]/1 `size_type`, implementation-defined ([container.requirements]); modelled as `Nat`. -/
def VectorC.sizeType (α A : Type) : Type := SizeType

/-- `difference_type`; modelled as `Int`. -/
def VectorC.diffType (α A : Type) : Type := DiffType

/-- [vector.overview]/1: an iterator (or pointer, or reference) to an element
is modelled by the storage tag of the array it refers to and its index. -/
structure VectorC.Iter where
  /-- The array the iterator refers to. -/
  storage : Nat
  /-- The index into the array. -/
  index : Nat
  deriving Repr, DecidableEq

/-- [vector.overview]/4 `size()`. -/
def VectorC.size (v : VectorC α A) : SizeType := v.elems.length

/-- [vector.overview]/1: `size() ≤ capacity()`. -/
def VectorC.Invariant (v : VectorC α A) : Prop := v.elems.length ≤ v.capacity

/-- [vector.overview]/2: an iterator is valid for a vector when it refers to
the vector's current array and its index is within `[0, size()]`. -/
def VectorC.Valid (v : VectorC α A) (it : VectorC.Iter) : Prop :=
  it.storage = v.storage ∧ it.index ≤ v.size

/-- [vector.overview]/1: the implementation choices of a `vector`: the
largest number of elements it can hold and the growth policy. -/
structure VectorImpl where
  /-- `max_size()`. -/
  maxSize : Nat
  /-- The capacity chosen when reallocating for at least `n` elements. -/
  growth : Nat → Nat → Nat

/-- The laws a growth policy satisfies: the new capacity is at least the
required size and is positive. -/
structure VectorImpl.Lawful (impl : VectorImpl) : Prop where
  /-- The new capacity is sufficient. -/
  growth_ge : ∀ n cap, n ≤ impl.growth n cap
  /-- The new capacity is positive. -/
  growth_pos : ∀ n cap, 0 < impl.growth n cap

/-- [vector.overview]/3: `T` must be a complete type and satisfy
`Cpp17CopyInsertable` and `Cpp17CopyAssignable`. -/
structure VectorC.ElementRequirements (α : Type) [CopyInsertable α] where
  /-- Copy assignment for an element. -/
  assign : α → α → α
  /-- Assignment leaves the assigned value. -/
  assign_eq : ∀ a b, assign a b = b

/-- [vector.overview]/1, /4: `get_allocator()`. -/
def VectorC.getAllocator (v : VectorC α A) : A := v.alloc

/-- [vector.overview]/4 `empty()`. -/
def VectorC.empty (v : VectorC α A) : Bool := v.elems.isEmpty

theorem VectorC.empty_iff (v : VectorC α A) : v.empty = true ↔ v.size = 0 := by
  simp [VectorC.empty, VectorC.size]

/-- [vector.overview]/4 `max_size()`. -/
def VectorC.maxSize (impl : VectorImpl) (v : VectorC α A) : SizeType := impl.maxSize

/-- [vector.overview]/4: `begin()`: the first element of the current array. -/
def VectorC.begin (v : VectorC α A) : VectorC.Iter := ⟨v.storage, 0⟩

/-- [vector.overview]/4: `end()`: the past-the-end position of the current array. -/
def VectorC.end (v : VectorC α A) : VectorC.Iter := ⟨v.storage, v.size⟩

/-- [vector.overview]/2: `begin()` and `end()` are valid iterators. -/
theorem VectorC.begin_valid (v : VectorC α A) : v.Valid v.begin := ⟨rfl, Nat.zero_le _⟩

theorem VectorC.end_valid (v : VectorC α A) : v.Valid v.end := ⟨rfl, Nat.le_refl _⟩

/-- [vector.overview]/2: after a reallocation (a change of storage tag) every
iterator to the old array is invalid. -/
theorem VectorC.realloc_invalidates {v v' : VectorC α A} (it : VectorC.Iter)
    (h : it.storage = v.storage) (hst : v'.storage ≠ v.storage) : ¬ v'.Valid it := by
  intro ⟨h1, _⟩
  exact hst (h1.symm.trans h)

/-- [vector.overview]/2: a change of storage tag invalidates at least the
iterators that were valid before. -/
theorem VectorC.invalidated_mem {v v' : VectorC α A} (hst : v'.storage ≠ v.storage) :
    ∃ it, v.Valid it ∧ ¬ v'.Valid it :=
  ⟨v.begin, v.begin_valid, v.realloc_invalidates v.begin rfl hst⟩

/-- [vector.overview]/4: the element an iterator refers to. -/
def VectorC.read (v : VectorC α A) (it : VectorC.Iter) : Option α :=
  v.elems[it.index]?

/-- [vector.overview]/4: reading a valid iterator yields the element at its index. -/
theorem VectorC.read_eq (v : VectorC α A) {i : Nat} (hi : i < v.size) :
    v.read ⟨v.storage, i⟩ = some v.elems[i] := List.getElem?_eq_getElem hi

/-- [vector.overview]/4: `T*` pointer arithmetic is modelled by index arithmetic. -/
def VectorC.Iter.add (it : VectorC.Iter) (n : Nat) : VectorC.Iter := ⟨it.storage, it.index + n⟩

/-! ## [vector.cons] Constructors -/

/-- [vector.cons]/1: `explicit vector(const Allocator& alloc = Allocator())`:
an empty vector with no storage. -/
def vectorDefault (a : A) : VectorC α A := ⟨[], 0, 0, a⟩

/-- [vector.cons]/1. -/
theorem vectorDefault_size (a : A) : (vectorDefault (α := α) a).size = 0 := rfl

/-- [vector.cons]/1. -/
theorem vectorDefault_capacity (a : A) : (vectorDefault (α := α) a).capacity = 0 := rfl

/-- [vector.cons]/2: `explicit vector(size_type n)`: `n` default-inserted elements. -/
def vectorOfCount [DefaultInsertable α] (a : A) (n : Nat) : VectorC α A :=
  ⟨List.replicate n (DefaultInsertable.default : α), n, 0, a⟩

/-- [vector.cons]/2. -/
theorem vectorOfCount_size [DefaultInsertable α] (a : A) (n : Nat) :
    (vectorOfCount (α := α) a n).size = n := by simp [VectorC.size, vectorOfCount]

/-- [vector.cons]/3: `vector(size_type n, const T& value, const Allocator& alloc = Allocator())`:
`n` copies of `value`. -/
def vectorOfCountValue [CopyInsertable α] (a : A) (n : Nat) (value : α) : VectorC α A :=
  ⟨List.replicate n (CopyInsertable.copy value), n, 0, a⟩

/-- [vector.cons]/3: the elements are copies of `value`. -/
theorem vectorOfCountValue_mem [CopyInsertable α] (a : A) (n : Nat) (value : α) (y : α) :
    y ∈ (vectorOfCountValue a n value).elems ↔ (n > 0 ∧ y = CopyInsertable.copy value) := by
  simp [vectorOfCountValue, List.mem_replicate, Nat.pos_iff_ne_zero]

/-- [vector.cons]/4: `vector(InputIterator first, InputIterator last, const Allocator& alloc = Allocator())`
(and /5 `vector(from_range_t, R&& rg, ...)`): a vector holding the elements of a
range, in order. -/
def vectorOfRange (a : A) (rg : Range α) : VectorC α A :=
  ⟨rg, rg.length, 0, a⟩

/-- [vector.cons]/4. -/
theorem vectorOfRange_size (a : A) (rg : Range α) : (vectorOfRange a rg).size = rg.length := rfl

/-- [vector.cons]/7: `vector(const vector& x)`: the copy has the same elements and
capacity; it has its own storage. -/
def vectorCopy (v : VectorC α A) (storage : Nat) : VectorC α A :=
  { v with storage := storage }

/-- [vector.cons]/7. -/
theorem vectorCopy_elems (v : VectorC α A) (storage : Nat) :
    (vectorCopy v storage).elems = v.elems := rfl

/-- [vector.cons]/8: `vector(vector&& x)`: the moved-from vector is left empty
(`x` is guaranteed to be `empty()`), the storage is transferred. -/
def vectorMove (v : VectorC α A) : VectorC α A × VectorC α A :=
  (v, ⟨[], 0, v.storage + 1, v.alloc⟩)

/-- [vector.cons]/8. -/
theorem vectorMove_movedFrom_empty (v : VectorC α A) : (vectorMove v).2.size = 0 := rfl

/-- [vector.cons]/9: `vector(initializer_list<T>, const Allocator& alloc = Allocator())`:
a vector holding the initializer list's elements. -/
def vectorOfInitList (a : A) (il : List α) : VectorC α A := vectorOfRange a il

/-- [vector.cons]/1: the specification of the default constructor. -/
def vectorDefaultSpec : CtorSpec A (VectorC α A) where
  pre := fun _ => True
  result a v := v = vectorDefault a
  exspec := .only [.allocate, .other]
  complexity := .constant

/-- [vector.cons]/2: `vector(n)`: `n` default insertions; throws what the
element constructor or the allocator throws. -/
def vectorOfCountSpec [DefaultInsertable α] : CtorSpec (A × Nat) (VectorC α A) where
  pre := fun _ => True
  result p v := v = vectorOfCount p.1 p.2
  exspec := .only [.allocate, .defaultCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2 }

/-- [vector.cons]/3: `vector(n, value)`: `n` copy constructions of `value`. -/
def vectorOfCountValueSpec [CopyInsertable α] : CtorSpec (A × Nat × α) (VectorC α A) where
  pre := fun _ => True
  result p v := v = vectorOfCountValue p.1 p.2.1 p.2.2
  exspec := .only [.allocate, .copyCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2.1 }

/-- [vector.cons]/4, /5: the range constructors: linear in `distance(first, last)`. -/
def vectorOfRangeSpec : CtorSpec (A × Range α) (VectorC α A) where
  pre := fun _ => True
  result p v := v = vectorOfRange p.1 p.2
  exspec := .only [.allocate, .copyCtor, .moveCtor, .iteratorOp]
  complexity := .linear .distance
  cost := fun p => { Cost.zero with ctors := p.2.length }

/-- [vector.cons]/7: the copy constructor. -/
def vectorCopySpec (storage : Nat) : CtorSpec (VectorC α A) (VectorC α A) where
  pre := fun _ => True
  result v v' := v' = vectorCopy v storage
  exspec := .only [.allocate, .copyCtor]
  complexity := .linear .size
  cost := fun v => { Cost.zero with ctors := v.size }

/-- [vector.cons]/8: the move constructor: `noexcept`; constant complexity;
the moved-from vector is empty. -/
def vectorMoveSpec : CtorSpec (VectorC α A) (VectorC α A × VectorC α A) where
  pre := fun _ => True
  result v v' := v' = vectorMove v
  exspec := .none
  complexity := .constant

/-- [vector.cons]/10: `vector& operator=(const vector& x)`: the elements are copies of
`x`'s; linear in `x.size()`; throws what the copy constructor throws;
`propagate_on_container_move_assignment` does not apply to copy assignment. -/
def VectorC.copyAssign (v : VectorC α A) (x : VectorC α A) (storage : Nat) : VectorC α A :=
  { x with storage := storage, alloc := v.alloc }

/-- [vector.cons]/11: `vector& operator=(vector&& x)`: takes `x`'s elements; the moved-from
vector is left `empty()`; linear. -/
def VectorC.moveAssign (allocEqual : Bool) (v : VectorC α A) (x : VectorC α A) :
    VectorC α A × VectorC α A :=
  if allocEqual then (x, ⟨[], 0, x.storage + 1, x.alloc⟩)
  else (vectorCopy x (v.storage + 1), ⟨[], 0, x.storage + 1, x.alloc⟩)

/-- [vector.cons]/12: `vector& operator=(initializer_list<T>)`: assigns the list's elements. -/
def VectorC.initListAssign (v : VectorC α A) (il : List α) : VectorC α A :=
  ⟨il, max v.capacity il.length, if il.length > v.capacity then v.storage + 1 else v.storage, v.alloc⟩

/-- [vector.cons]/10–12: the specifications of the three assignment operators. -/
def VectorC.copyAssignSpec (storage : Nat) : MemberSpec (VectorC α A) (VectorC α A) Unit where
  pre := fun _ _ => True
  effects v x s' := s' = v.copyAssign x storage
  returns := fun _ _ _ r => r = ()
  exspec := .only [.copyCtor, .assign]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [vector.cons]/11: `noexcept(propagate_on_container_move_assignment || is_always_equal)`. -/
def VectorC.moveAssignSpec (t : AllocatorTraits) [Allocator A] : MemberSpec (VectorC α A) (VectorC α A) Unit where
  pre := fun _ _ => True
  effects v x s' := (VectorC.moveAssign (Allocator.equal v.alloc x.alloc) v x).1 = s'
  returns := fun _ _ _ r => r = ()
  exspec := .only [.moveCtor, .moveAssign]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [vector.cons]/12. -/
def VectorC.initListAssignSpec : MemberSpec (VectorC α A) (List α) Unit where
  pre := fun _ _ => True
  effects v il s' := s' = v.initListAssign il
  returns := fun _ _ _ r => r = ()
  exspec := .only [.copyCtor, .assign]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [vector.cons]/11: the move assignment leaves the source empty. -/
theorem VectorC.moveAssign_src_empty (eq : Bool) (v x : VectorC α A) :
    (v.moveAssign eq x).2.size = 0 := by
  unfold VectorC.moveAssign
  split <;> simp [VectorC.size]

/-- [vector.cons]/11: the move assignment installs the source's elements. -/
theorem VectorC.moveAssign_elems (eq : Bool) (v x : VectorC α A) :
    (v.moveAssign eq x).1.elems = x.elems := by
  unfold VectorC.moveAssign
  split <;> simp [vectorCopy]

/-! ## [vector.capacity] Capacity -/

/-- [vector.capacity]/1–4: `size()`, `max_size()`, `empty()` and `capacity()` are
`noexcept`, constant-time observers. -/
def VectorC.sizeSpec : MemberSpec (VectorC α A) Unit SizeType where
  pre := fun _ _ => True
  effects s _ s' := s' = s
  returns s _ _ r := r = s.size
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.capacity]/4: `capacity()`. -/
def VectorC.capacitySpec : MemberSpec (VectorC α A) Unit SizeType where
  pre := fun _ _ => True
  effects s _ s' := s' = s
  returns s _ _ r := r = s.capacity
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.capacity]/1: `reserve(n)` reallocates if and only if `n > capacity()`. -/
def VectorC.reallocates (v : VectorC α A) (n : Nat) : Bool := n > v.capacity

/-- [vector.capacity]/1: the state after `reserve(n)`, given that it does not
throw; a reallocation installs a new storage tag. -/
def VectorC.reserve (impl : VectorImpl) (v : VectorC α A) (n : Nat) : VectorC α A :=
  if n > v.capacity then ⟨v.elems, impl.growth n v.capacity, v.storage + 1, v.alloc⟩ else v

/-- [vector.capacity]/1: the result of `reserve` satisfies the invariant when
the policy is lawful. -/
theorem VectorC.reserve_invariant (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A) (n : Nat)
    (hv : v.Invariant) : (v.reserve impl n).Invariant := by
  unfold VectorC.reserve
  split
  · rename_i hn
    exact Nat.le_trans (Nat.le_trans hv (by omega)) (hl.growth_ge n v.capacity)
  · exact hv

/-- [vector.capacity]/1: `reserve` keeps the elements. -/
theorem VectorC.reserve_elems (impl : VectorImpl) (v : VectorC α A) (n : Nat) :
    (v.reserve impl n).elems = v.elems := by
  unfold VectorC.reserve
  split <;> rfl

/-- [vector.capacity]/1: after `reserve(n)` the capacity is at least `n`. -/
theorem VectorC.reserve_capacity (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A) (n : Nat) :
    n ≤ (v.reserve impl n).capacity := by
  unfold VectorC.reserve
  split
  · exact hl.growth_ge _ _
  · rename_i h
    omega

/-- [vector.capacity]/1: `reserve(n)` with `n ≤ capacity()` leaves the vector
unchanged, so no iterator is invalidated. -/
theorem VectorC.reserve_keeps (impl : VectorImpl) (v : VectorC α A) (n : Nat) (h : n ≤ v.capacity) :
    v.reserve impl n = v := by
  unfold VectorC.reserve
  rw [if_neg]
  omega

/-- [vector.capacity]/1: `reserve(n)` throws `length_error` if `n > max_size()`;
otherwise it reallocates iff `n > capacity()`. -/
def VectorC.reserveSpec (impl : VectorImpl) : MemberSpec (VectorC α A) Nat Unit where
  pre := fun v n => n ≤ impl.maxSize
  effects v n v' := v' = v.reserve impl n
  returns := fun _ _ _ r => r = ()
  exspec := .only [.lengthError, .allocate, .other]
  onException := fun _ => .unspecified
  complexity := .constant

/-- [vector.capacity]/2: `shrink_to_fit()` is a non-binding request to reduce
`capacity()` to `size()`; the draft leaves the effects unspecified. -/
def VectorC.shrinkToFitSpec : MemberSpec (VectorC α A) Unit Unit where
  pre := fun _ _ => True
  effects := fun _ _ _ => True
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .other]
  onException := fun _ => .unspecified
  complexity := .ifReallocation (.linear .size) .constant

/-- [vector.capacity]/3: `operator[](size_type n)`: the element at index `n`;
`\expects n < size()`; no bounds checking. -/
def VectorC.getElem? (v : VectorC α A) (n : Nat) : Option α := v.elems[n]?

/-- [vector.capacity]/3. -/
def VectorC.opIndexSpec : MemberSpec (VectorC α A) Nat α where
  pre s a := a < s.size
  effects s a s' := s' = s
  returns s a _ r := s.getElem? a = some r
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.capacity]/3: `at(n)`: like `operator[]` but throws `out_of_range`
when `n >= size()`. -/
def VectorC.atSpec : MemberSpec (VectorC α A) Nat α where
  pre := fun _ _ => True
  effects := fun s a s' => s' = s
  returns s a _ r := s.getElem? a = some r
  exspec := .only [.other]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.capacity]/4: `front()` / `back()`: `\expects !empty()`. -/
def VectorC.frontSpec : MemberSpec (VectorC α A) Unit α where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s
  returns s _ _ r := s.elems.head? = some r
  onException := fun _ => .noEffects
  exspec := .none
  complexity := .constant

/-- [vector.capacity]/4: `back()`. -/
def VectorC.backSpec : MemberSpec (VectorC α A) Unit α where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s
  returns s _ _ r := s.elems.getLast? = some r
  onException := fun _ => .noEffects
  exspec := .none
  complexity := .constant

/-! ## [vector.data] Data -/

/-- [vector.data]/1: `data()`: a pointer to the first element of the array. For an
empty vector it is a pointer that may be null; the model uses the address of the
(first, absent) slot of the current array. -/
def VectorC.data (v : VectorC α A) : VectorC.Iter := ⟨v.storage, 0⟩

/-- [vector.data]/1: `data() + n`: pointer arithmetic. -/
def VectorC.dataAdd (v : VectorC α A) (n : Nat) : VectorC.Iter := ⟨v.storage, n⟩

/-- [vector.data]/1: `[data(), data() + size())` is a valid range and `data() + n`
addresses the `n`-th element. -/
theorem VectorC.dataAdd_valid (v : VectorC α A) {n : Nat} (hn : n < v.size) :
    v.Valid (v.dataAdd n) := ⟨rfl, Nat.le_of_lt hn⟩

theorem VectorC.dataAdd_read (v : VectorC α A) {n : Nat} (hn : n < v.size) :
    v.read (v.dataAdd n) = some v.elems[n] := v.read_eq hn

/-- [vector.data]/1: `data()` is valid even for an empty vector (index `0`). -/
theorem VectorC.data_valid (v : VectorC α A) : v.Valid (v.data) := ⟨rfl, Nat.zero_le _⟩

/-- [vector.data]/1: a reallocation changes `data()`. -/
theorem VectorC.data_realloc {v v' : VectorC α A} (h : v'.storage ≠ v.storage) :
    v'.data ≠ v.data := fun h' => h (congrArg VectorC.Iter.storage h')

/-! ## [vector.modifiers] Modifiers -/

/-- [vector.modifiers]/4: `append_range(R&& rg)`: appends the elements of the range in order;
same reallocation rule as `push_back`. -/
def VectorC.appendRange (impl : VectorImpl) (v : VectorC α A) (rg : Range α) : VectorC α A :=
  if v.size + rg.length > v.capacity then
    ⟨v.elems ++ rg, impl.growth (v.size + rg.length) v.capacity, v.storage + 1, v.alloc⟩
  else
    ⟨v.elems ++ rg, v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/4: the elements are appended in order. -/
theorem VectorC.appendRange_elems (impl : VectorImpl) (v : VectorC α A) (rg : Range α) :
    (v.appendRange impl rg).elems = v.elems ++ rg := by
  unfold VectorC.appendRange
  split <;> rfl

/-- [vector.modifiers]/4: reallocation happens iff the range does not fit. -/
theorem VectorC.appendRange_realloc_iff (impl : VectorImpl) (v : VectorC α A) (rg : Range α) :
    (v.appendRange impl rg).storage ≠ v.storage ↔ (v.size + rg.length > v.capacity) := by
  unfold VectorC.appendRange
  split
  · rename_i h; simp [Nat.succ_ne_self, h]
  · rename_i h; simp [h]

/-- [vector.modifiers]/4: specification; linear in the range's distance. -/
def VectorC.appendRangeSpec (impl : VectorImpl) : MemberSpec (VectorC α A) (Range α) Unit where
  pre := fun _ _ => True
  effects v rg s' := s' = v.appendRange impl rg
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .linear .distance

/-- The amortized-growth rule for `push_back`: reallocation happens exactly
when `size() == capacity()`. -/
def VectorC.full (v : VectorC α A) : Bool := v.size == v.capacity

/-- [vector.modifiers]/1: `push_back(const T& x)` / /2 `push_back(T&& x)` /
/3 `emplace_back(Args&&... args)`: append one element, reallocating if full. -/
def VectorC.pushBack (impl : VectorImpl) (v : VectorC α A) (x : α) : VectorC α A :=
  if v.full then
    ⟨v.elems ++ [x], impl.growth (v.size + 1) v.capacity, v.storage + 1, v.alloc⟩
  else
    ⟨v.elems ++ [x], v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/1–3: the element is appended. -/
theorem VectorC.pushBack_elems (impl : VectorImpl) (v : VectorC α A) (x : α) :
    (v.pushBack impl x).elems = v.elems ++ [x] := by
  unfold VectorC.pushBack
  split <;> rfl

/-- [vector.modifiers]/1–3: the size grows by one. -/
theorem VectorC.pushBack_size (impl : VectorImpl) (v : VectorC α A) (x : α) :
    (v.pushBack impl x).size = v.size + 1 := by
  show (v.pushBack impl x).elems.length = v.elems.length + 1
  rw [VectorC.pushBack_elems, List.length_append]
  simp

/-- [vector.modifiers]/1–3: reallocation happens iff the vector was full. -/
theorem VectorC.pushBack_realloc_iff (impl : VectorImpl) (v : VectorC α A) (x : α) :
    (v.pushBack impl x).storage ≠ v.storage ↔ v.full = true := by
  unfold VectorC.pushBack
  split
  · rename_i h
    simp [Nat.succ_ne_self, h]
  · rename_i h
    simp [h]

/-- [vector.modifiers]/1–3: the invariant is preserved. -/
theorem VectorC.pushBack_invariant (impl : VectorImpl) (hl : impl.Lawful) (v : VectorC α A) (x : α)
    (hv : v.Invariant) : (v.pushBack impl x).Invariant := by
  unfold VectorC.pushBack
  split
  · simp only [VectorC.Invariant]
    rw [List.length_append]
    simp only [List.length_singleton]
    exact hl.growth_ge _ _
  · rename_i hf
    simp only [VectorC.full, beq_iff_eq] at hf
    simp only [VectorC.Invariant]
    rw [List.length_append]
    simp only [List.length_singleton]
    have hne : v.elems.length ≠ v.capacity := hf
    have hlt : v.elems.length < v.capacity := Nat.lt_of_le_of_ne hv hne
    exact Nat.succ_le_of_lt hlt

/-- [vector.modifiers]/1–3: if no reallocation happens, every iterator valid
before remains valid (iterators are not invalidated). -/
theorem VectorC.pushBack_valid_keep (impl : VectorImpl) (v : VectorC α A) (x : α)
    (h : ¬ v.full = true) (it : VectorC.Iter) (hit : v.Valid it) : (v.pushBack impl x).Valid it := by
  unfold VectorC.pushBack
  split
  · exact absurd (by assumption) h
  · refine ⟨hit.1, ?_⟩
    simp only [VectorC.size, List.length_append, List.length_singleton]
    exact Nat.le_trans hit.2 (Nat.le_succ _)

/-- [vector.modifiers]/1–3: if reallocation happens, every previously valid iterator is
invalidated ([vector.overview]/2). -/
theorem VectorC.pushBack_invalidates (impl : VectorImpl) (v : VectorC α A) (x : α)
    (h : v.full = true) (it : VectorC.Iter) (hit : v.Valid it) :
    ¬ (v.pushBack impl x).Valid it := by
  unfold VectorC.pushBack
  rw [show v.full = true from h]
  simp only
  exact v.realloc_invalidates it hit.1 (by simp)

/-- [vector.modifiers]/1: `push_back(const T& x)`: copies `x`. -/
def VectorC.pushBackSpec (impl : VectorImpl) : MemberSpec (VectorC α A) α Unit where
  pre := fun _ _ => True
  effects := fun v x v' => v' = v.pushBack impl x
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .ifReallocation (.linear .size) .constant

/-- [vector.modifiers]/2: `push_back(T&& x)`: moves `x`. -/
def VectorC.pushBackMoveSpec (impl : VectorImpl) : MemberSpec (VectorC α A) α Unit where
  pre := fun _ _ => True
  effects := fun v x v' => v' = v.pushBack impl x
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .moveCtor]
  onException := fun _ => .noEffects
  complexity := .ifReallocation (.linear .size) .constant

/-- [vector.modifiers]/3: `emplace_back(args...)`: appends the constructed element. -/
def VectorC.emplaceBackSpec [EmplaceConstructible α Arg] (impl : VectorImpl) :
    MemberSpec (VectorC α A) Arg Unit where
  pre := fun _ _ => True
  effects := fun v a v' => v' = v.pushBack impl (EmplaceConstructible.emplace a)
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .other]
  onException := fun _ => .noEffects
  complexity := .ifReallocation (.linear .size) .constant

/-- [vector.modifiers]/5: the position `pos` of an insertion: an index into the
elements; the elements before `pos` are kept, the new elements are inserted,
and the rest are shifted up. -/
def VectorC.insertAt (v : VectorC α A) (pos : Nat) (xs : List α) : VectorC α A :=
  ⟨v.elems.take pos ++ (xs ++ v.elems.drop pos), v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/5: the elements after an insertion without reallocation. -/
theorem VectorC.insertAt_elems (v : VectorC α A) (pos : Nat) (xs : List α) :
    (v.insertAt pos xs).elems = v.elems.take pos ++ (xs ++ v.elems.drop pos) := rfl

/-- [vector.modifiers]/5: insertion adds the inserted elements. -/
theorem VectorC.insertAt_size (v : VectorC α A) (pos : Nat) (xs : List α) (h : pos ≤ v.size) :
    (v.insertAt pos xs).size = v.size + xs.length := by
  show (v.elems.take pos ++ (xs ++ v.elems.drop pos)).length = v.elems.length + xs.length
  simp only [List.length_append, List.length_drop]
  have h' : pos ≤ v.elems.length := h
  rw [List.length_take_of_le h']
  omega

/-- [vector.modifiers]/5: insertion keeps the prefix before `pos` in place. -/
theorem VectorC.insertAt_prefix (v : VectorC α A) (pos : Nat) (xs : List α) :
    v.elems.take pos <+ (v.insertAt pos xs).elems := by
  rw [VectorC.insertAt_elems]
  exact List.sublist_append_left _ _

/-- [vector.modifiers]/5: `insert(pos, x)`: inserts a copy of `x` before `pos`,
reallocating if needed; complexity linear in the distance from `pos` to `end()`
plus one; if reallocation happens all iterators are invalidated, otherwise only
those at or after `pos`. -/
def VectorC.insertSpec (impl : VectorImpl) : MemberSpec (VectorC α A) (Nat × α) Unit where
  pre s a := a.1 ≤ s.size
  effects s a v' := v' = s.insertAt a.1 [a.2]
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .linearInsertedPlusDistanceToEnd

/-- [vector.modifiers]/5: `insert_range(position, R&& rg)`: inserts the range before
`position`, with the invalidation rule of `insert`. -/
def VectorC.insertRangeSpec (impl : VectorImpl) : MemberSpec (VectorC α A) (Nat × Range α) Unit where
  pre s a := a.1 ≤ s.size
  effects s a s' := s' = s.insertAt a.1 a.2
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .linearInsertedPlusDistanceToEnd

/-- [vector.modifiers]/5: `emplace(position, args...)`: constructs the element in place
before `position`; returns an iterator to the new element. -/
def VectorC.emplaceSpec [EmplaceConstructible α Arg] (impl : VectorImpl) :
    MemberSpec (VectorC α A) (Nat × Arg) VectorC.Iter where
  pre s a := a.1 ≤ s.size
  effects s a s' := s' = s.insertAt a.1 [EmplaceConstructible.emplace a.2]
  returns s a s' r := r = ⟨s'.storage, a.1⟩
  exspec := .only [.allocate, .other]
  onException := fun _ => .noEffects
  complexity := .linearInsertedPlusDistanceToEnd

/-- [vector.modifiers]/5: `insert(position, n, x)` inserts `n` copies of `x`. -/
def VectorC.insertNSpec (impl : VectorImpl) : MemberSpec (VectorC α A) (Nat × Nat × α) Unit where
  pre s a := a.1 ≤ s.size
  effects s a s' := s' = s.insertAt a.1 (List.replicate a.2.1 a.2.2)
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .linearInsertedPlusDistanceToEnd

/-- [vector.modifiers]/7: `erase(pos)`: removes the element at `pos`; returns an
iterator to the element that followed the erased one (or `end()`). -/
def VectorC.erase (v : VectorC α A) (pos : Nat) : VectorC α A × VectorC.Iter :=
  (⟨v.elems.eraseIdx pos, v.capacity, v.storage, v.alloc⟩, ⟨v.storage, pos⟩)

/-- [vector.modifiers]/7: `erase` removes exactly one element when `pos < size()`. -/
theorem VectorC.erase_size (v : VectorC α A) (pos : Nat) (h : pos < v.size) :
    (v.erase pos).1.size = v.size - 1 := by
  simp only [VectorC.erase, VectorC.size, List.length_eraseIdx_of_lt h]

/-- [vector.modifiers]/7: `erase` keeps the elements before `pos` and shifts the rest down. -/
theorem VectorC.erase_elems (v : VectorC α A) (pos : Nat) :
    (v.erase pos).1.elems = v.elems.take pos ++ (v.elems.drop pos).tail := by
  simp [VectorC.erase, List.eraseIdx_eq_take_drop_succ]

/-- [vector.modifiers]/7: the iterator returned by `erase` points at the
element that followed the erased element and is valid. -/
theorem VectorC.erase_returns_valid (v : VectorC α A) (pos : Nat) (h : pos < v.size) :
    (v.erase pos).1.Valid (v.erase pos).2 := by
  refine ⟨rfl, ?_⟩
  show pos ≤ (v.elems.eraseIdx pos).length
  have h' : pos < v.elems.length := h
  rw [List.length_eraseIdx_of_lt h']
  omega

/-- [vector.modifiers]/7: `erase` keeps the elements before `pos` in place, so
iterators before `pos` stay valid. -/
theorem VectorC.erase_prefix (v : VectorC α A) (pos : Nat) :
    v.elems.take pos <+ (v.erase pos).1.elems := by
  rw [VectorC.erase_elems]
  exact List.sublist_append_left _ _

/-- [vector.modifiers]/8: `erase(first, last)`: erases the elements in the range. -/
def VectorC.eraseRange (v : VectorC α A) (first last : Nat) : VectorC α A × VectorC.Iter :=
  (⟨v.elems.take first ++ v.elems.drop last, v.capacity, v.storage, v.alloc⟩,
   ⟨v.storage, first⟩)

/-- [vector.modifiers]/8: `erase(first, last)` removes `last - first` elements. -/
theorem VectorC.eraseRange_size (v : VectorC α A) (first last : Nat) (h1 : first ≤ last)
    (h2 : last ≤ v.size) : (v.eraseRange first last).1.size = v.size - (last - first) := by
  show (v.elems.take first ++ v.elems.drop last).length = v.elems.length - (last - first)
  have h2' : last ≤ v.elems.length := h2
  simp only [List.length_append, List.length_take, List.length_drop]
  have h' : first ≤ v.elems.length := Nat.le_trans h1 h2'
  rw [Nat.min_eq_left h']
  omega

/-- [vector.modifiers]/8: the elements before `first` are kept in place. -/
theorem VectorC.eraseRange_prefix (v : VectorC α A) (first last : Nat) :
    v.elems.take first <+ (v.eraseRange first last).1.elems := by
  rw [VectorC.eraseRange]
  exact List.sublist_append_left _ _

/-- [vector.capacity]/1: `resize(sz)` and /2 `resize(sz, c)`: makes `size() == sz` by
appending default-inserted elements (or copies of `c`) or erasing at the end;
reallocates iff `sz > capacity()`; throws what the element constructor throws. -/
def VectorC.resize (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) : VectorC α A :=
  if sz > v.size then
    if sz > v.capacity then
      ⟨v.elems ++ List.replicate (sz - v.size) d, impl.growth sz v.capacity, v.storage + 1, v.alloc⟩
    else
      ⟨v.elems ++ List.replicate (sz - v.size) d, v.capacity, v.storage, v.alloc⟩
  else
    (v.eraseRange sz v.size).1

/-- [vector.capacity]/1–2: `resize` makes the size `sz`. -/
theorem VectorC.resize_size (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) :
    (v.resize impl sz d).size = sz := by
  unfold VectorC.resize
  split
  · rename_i h
    simp only [VectorC.size] at h
    have haddeq : v.elems.length + (sz - v.elems.length) = sz := by
      rw [Nat.add_comm]
      exact Nat.sub_add_cancel (Nat.le_of_lt h)
    split
    · simp only [VectorC.size, List.length_append, List.length_replicate]
      exact haddeq
    · simp only [VectorC.size, List.length_append, List.length_replicate]
      exact haddeq
  · rename_i h
    rw [v.eraseRange_size sz v.size (Nat.le_of_not_lt h) (Nat.le_refl _)]
    have key : ∀ m n : Nat, n ≤ m → m - (m - n) = n := fun m n hn => by omega
    exact key v.size sz (Nat.le_of_not_lt h)

/-- [vector.capacity]/1–2: `resize` to a size not larger than `size()` erases at the end
without reallocating. -/
theorem VectorC.resize_shrink (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) (h : sz ≤ v.size) :
    v.resize impl sz d = (v.eraseRange sz v.size).1 := by
  simp only [VectorC.resize, Nat.not_lt.mpr h]
  rfl

/-- [vector.capacity]/1–2: `resize` reallocates iff it grows past the capacity. -/
theorem VectorC.resize_realloc_iff (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) :
    (v.resize impl sz d).storage ≠ v.storage ↔ (sz > v.size ∧ sz > v.capacity) := by
  unfold VectorC.resize
  split
  · rename_i h1
    split
    · rename_i h2; simp [Nat.succ_ne_self, h1, h2]
    · rename_i h2; simp [h2]
  · rename_i h1
    have hs : (v.eraseRange sz v.size).1.storage = v.storage := rfl
    simp only [h1, false_and]
    rw [hs]
    simp

/-- [vector.capacity]/1–2: `resize` keeps the existing elements in place. -/
theorem VectorC.resize_prefix (impl : VectorImpl) (v : VectorC α A) (sz : Nat) (d : α) :
    (v.resize impl sz d).elems.take (min sz v.size) = v.elems.take (min sz v.size) := by
  unfold VectorC.resize
  split
  · rename_i h
    split
    · show (v.elems ++ List.replicate (sz - v.size) d).take (min sz v.size) = v.elems.take (min sz v.size)
      rw [List.take_append]
      have hm : min sz v.size - v.elems.length = 0 :=
        Nat.sub_eq_zero_of_le (Nat.min_le_right sz v.size)
      rw [hm, List.take_zero, List.append_nil]
    · show (v.elems ++ List.replicate (sz - v.size) d).take (min sz v.size) = v.elems.take (min sz v.size)
      rw [List.take_append]
      have hm : min sz v.size - v.elems.length = 0 :=
        Nat.sub_eq_zero_of_le (Nat.min_le_right sz v.size)
      rw [hm, List.take_zero, List.append_nil]
  · rename_i h
    have hm : min sz v.size = sz := Nat.min_eq_left (Nat.le_of_not_lt h)
    rw [hm]
    have hle : sz ≤ v.elems.length := Nat.le_of_not_lt h
    show (v.elems.take sz ++ v.elems.drop v.size).take sz = v.elems.take sz
    rw [List.take_append]
    simp only [List.take_take, Nat.min_self, List.length_take_of_le hle, Nat.sub_self,
      List.take_zero, List.append_nil]

/-- [vector.capacity]/1–2: the specification of `resize`. -/
def VectorC.resizeSpec (impl : VectorImpl) : MemberSpec (VectorC α A) (Nat × α) Unit where
  pre := fun _ _ => True
  effects v a s' := s' = v.resize impl a.1 a.2
  returns := fun _ _ _ r => r = ()
  exspec := .only [.allocate, .defaultCtor, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .linear .inserted

/-- [vector.modifiers]/7: `erase(pos)`: linear in the distance from `pos` to `end()`. -/
def VectorC.eraseSpec : MemberSpec (VectorC α A) Nat VectorC.Iter where
  pre s a := a < s.size
  effects s a s' := s' = (s.erase a).1
  returns s a s' r := r = ⟨s'.storage, a⟩
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [vector.modifiers]/8: `erase(first, last)`. -/
def VectorC.eraseRangeSpec : MemberSpec (VectorC α A) (Nat × Nat) VectorC.Iter where
  pre s a := a.1 ≤ a.2 ∧ a.2 ≤ s.size
  effects s a s' := s' = (s.eraseRange a.1 a.2).1
  returns s a s' r := r = ⟨s'.storage, a.1⟩
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [vector.modifiers]/9: `pop_back()`: `\expects !empty()`; destroys the last element. -/
def VectorC.popBack (v : VectorC α A) : VectorC α A :=
  ⟨v.elems.eraseIdx (v.size - 1), v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/9: `pop_back` removes one element of a non-empty vector. -/
theorem VectorC.popBack_size (v : VectorC α A) (h : 0 < v.size) :
    v.popBack.size = v.size - 1 := by
  show (v.elems.eraseIdx (v.elems.length - 1)).length = v.elems.length - 1
  have h' : 0 < v.elems.length := h
  rw [List.length_eraseIdx_of_lt]
  omega

/-- [vector.modifiers]/9. -/
def VectorC.popBackSpec : MemberSpec (VectorC α A) Unit Unit where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s.popBack
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.modifiers]/10: `swap(x)`: exchanges the contents; iterators to the
elements remain valid but now refer to the other container's elements. -/
def VectorC.swap (v w : VectorC α A) : VectorC α A × VectorC α A := (w, v)

/-- [vector.modifiers]/10: after `swap`, the iterators of `w` are valid in the first
result and those of `v` in the second: no iterator is invalidated. -/
theorem VectorC.swap_valid_fst (v w : VectorC α A) (it : VectorC.Iter) (h : w.Valid it) :
    (v.swap w).1.Valid it := h

theorem VectorC.swap_valid_snd (v w : VectorC α A) (it : VectorC.Iter) (h : v.Valid it) :
    (v.swap w).2.Valid it := h

/-- [vector.modifiers]/10: `swap` exchanges the elements and the capacities. -/
theorem VectorC.swap_elems (v w : VectorC α A) : (v.swap w).1.elems = w.elems := rfl

/-- [vector.modifiers]/10: `swap`: constant complexity, `noexcept` iff
`propagate_on_container_swap || is_always_equal`. -/
def VectorC.swapSpec : MemberSpec (VectorC α A × VectorC α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s' = s.1.swap s.2
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [vector.modifiers]/10: `swap` is `noexcept` if `propagate_on_container_swap` or
`is_always_equal`. -/
theorem VectorC.swap_noexcept (t : AllocatorTraits) : t.noexceptSwapVector = true ↔
    (t.propagate_on_container_swap = true ∨ t.is_always_equal = true) := by
  simp [AllocatorTraits.noexceptSwapVector]

/-- [vector.modifiers]/11: `clear()`: destroys the elements; `size()` becomes `0`. -/
def VectorC.clear (v : VectorC α A) : VectorC α A :=
  ⟨[], v.capacity, v.storage, v.alloc⟩

/-- [vector.modifiers]/11: `clear` leaves the capacity unchanged. -/
theorem VectorC.clear_capacity (v : VectorC α A) : v.clear.capacity = v.capacity := rfl

/-- [vector.modifiers]/11: `clear` leaves the array (and `begin()`/`end()`
iterators at index 0) valid; all other iterators are invalidated (they are out of range). -/
theorem VectorC.clear_size (v : VectorC α A) : v.clear.size = 0 := rfl

/-- [vector.modifiers]/11: `clear` invalidates iterators to elements; the
iterators with index 0 remain valid. -/
theorem VectorC.clear_invalidates (v : VectorC α A) (it : VectorC.Iter) (hit : it.index > 0) :
    ¬ v.clear.Valid it := by
  intro ⟨h1, h2⟩
  simp only [VectorC.clear, VectorC.size, List.length_nil] at h2
  omega

/-- [vector.modifiers]/11: `clear()` throws nothing and is linear in `size()`
(`size()` destructor calls). -/
def VectorC.clearSpec : MemberSpec (VectorC α A) Unit Unit where
  pre := fun _ _ => True
  effects := fun v _ v' => v' = v.clear
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun v _ => { Cost.zero with dtors := v.size }

/-! ## [vector.erasure] Erasure -/

/-- [vector.erasure]/2: `erase_if(c, pred)` removes the elements for which
`pred` is true; the elements are kept in order. -/
def vectorEraseIf (c : VectorC α A) (predf : α → Bool) : SizeType × VectorC α A :=
  let kept := listRemove predf c.elems
  (c.size - kept.length, { c with elems := kept })

/-- [vector.erasure]/1: `erase(c, value)` is equivalent to
`erase_if(c, [&](const auto& elem) { return elem == value; })`. -/
def vectorErase [DecidableEq α] (c : VectorC α A) (value : α) : SizeType × VectorC α A :=
  vectorEraseIf c (fun e => decide (e = value))

/-- [vector.erasure]/1: `erase` is `erase_if` with the equality predicate. -/
theorem vectorErase_eq_eraseIf [DecidableEq α] (c : VectorC α A) (value : α) :
    vectorErase c value = vectorEraseIf c (fun e => decide (e = value)) := rfl

/-- [vector.erasure]/1–2: the elements left are exactly those for which the
predicate is false. -/
theorem vectorEraseIf_keep (c : VectorC α A) (predf : α → Bool) (y : α) :
    y ∈ (vectorEraseIf c predf).2.elems ↔ (y ∈ c.elems ∧ predf y = false) := by
  simp only [vectorEraseIf]
  exact listRemove_mem predf c.elems y

/-- [vector.erasure]/1–2: the count returned is the number of elements erased. -/
theorem vectorEraseIf_count (c : VectorC α A) (predf : α → Bool) :
    (vectorEraseIf c predf).1 + (vectorEraseIf c predf).2.size = c.size := by
  have h := listRemove_count predf c.elems
  have hle : (listRemove predf c.elems).length ≤ c.elems.length := by
    have h' := h
    omega
  simp only [vectorEraseIf, VectorC.size]
  exact Nat.sub_add_cancel hle

/-- [vector.erasure]/1–2: the capacity and the array are unchanged by erasure. -/
theorem vectorEraseIf_capacity (c : VectorC α A) (predf : α → Bool) :
    (vectorEraseIf c predf).2.capacity = c.capacity := rfl

/-- [vector.erasure]/2: `erase_if`: linear in `size()`; throws what the predicate throws. -/
def VectorC.eraseIfSpec : MemberSpec (VectorC α A) (α → Bool) SizeType where
  pre := fun _ _ => True
  effects c p s' := s' = (vectorEraseIf c p).2
  returns c p _ r := r = (vectorEraseIf c p).1
  exspec := .only [.predicate, .other]
  onException := fun _ => .unspecified
  complexity := .linear .size

end CppStd.Containers.Part05
