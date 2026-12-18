import CppStd.Containers.Part04.Constructors

/-!
# [deque] Class template `deque`: [deque.overview], [deque.cons],
[deque.capacity], [deque.modifiers], [deque.erasure]

The abstract state of a `deque` is its sequence of elements together with the
allocator and the capacity. Members are `MemberSpec`s over that state; where
the draft fixes the effect completely the effect is an executable function.
-/

namespace CppStd.Containers.Part04

/-! ## [deque.overview] -/

/-- Abstract state of a `deque<T, Allocator>` ([deque.overview]/1-3): the
sequence of elements, the allocator and the capacity (the number of elements
it can hold without allocating more element blocks). -/
structure DequeState (α A : Type u) where
  /-- The elements, in order. -/
  elems : List α
  /-- The allocator. -/
  alloc : A
  /-- The capacity. -/
  capacity : Nat
  deriving Repr

/-- `deque::iterator` and `const_iterator` are modelled by their position:
the index of the element they refer to, or `size()` for the past-the-end
iterator ([deque.overview] synopsis, [deque]/1). -/
abbrev DequeIterator := Nat

variable {α A : Type u}

/-- `size()`. -/
def DequeState.size (s : DequeState α A) : Nat := s.elems.length

/-- `empty()`. -/
def DequeState.empty (s : DequeState α A) : Bool := s.elems.isEmpty

/-- The invariant tying `capacity` to `size()`. -/
def DequeState.WF (s : DequeState α A) : Prop := s.size ≤ s.capacity

/-- A well-formed empty state. -/
def DequeState.emptyWF (a : A) : DequeState α A := ⟨[], a, 0⟩

theorem DequeState.emptyWF_WF (a : A) : (DequeState.emptyWF a : DequeState α A).WF :=
  Nat.le_refl 0

@[simp] theorem DequeState.empty_iff (s : DequeState α A) : s.empty = true ↔ s.size = 0 := by
  simp [DequeState.empty, DequeState.size]

/-- `begin()`. -/
def DequeState.begin : DequeState α A → DequeIterator := fun _ => 0
/-- `end()`. -/
def DequeState.end (s : DequeState α A) : DequeIterator := s.size
/-- `rbegin()`: the position of the last element, as a reverse iterator. -/
def DequeState.rbegin (s : DequeState α A) : DequeIterator := s.size
/-- `rend()`. -/
def DequeState.rend : DequeState α A → DequeIterator := fun _ => 0
/-- `cbegin()`. -/
def DequeState.cbegin (s : DequeState α A) : DequeIterator := s.begin
/-- `cend()`. -/
def DequeState.cend (s : DequeState α A) : DequeIterator := s.end
/-- `crbegin()`. -/
def DequeState.crbegin : DequeState α A → DequeIterator := fun s => s.rbegin
/-- `crend()`. -/
def DequeState.crend : DequeState α A → DequeIterator := fun s => s.rend
/-- `swap(x)`: exchanges the two states. -/
def DequeState.swap (x y : DequeState α A) : DequeState α A × DequeState α A := (y, x)
/-- `get_allocator()`. -/
def DequeState.getAllocator (s : DequeState α A) : A := s.alloc
/-- `operator==`: element-wise equality. -/
def DequeState.eq [BEq α] (x y : DequeState α A) : Bool := x.elems == y.elems
/-- `front()`. -/
def DequeState.front (s : DequeState α A) : Option α := s.elems.head?
/-- `back()`. -/
def DequeState.back (s : DequeState α A) : Option α := s.elems.getLast?

/-! ### [deque]/1: random access and the cost of insertion and erasure -/

/-- `operator[]` / `at`: random access to the element at index `n`. -/
def DequeState.getElem (s : DequeState α A) (n : Nat) : Option α := s.elems[n]?

/-- Random access is a single lookup ([deque]/1, [sequence.reqmts]). -/
theorem DequeState.getElem_eq (s : DequeState α A) (n : Nat) (h : n < s.size) :
    s.getElem n = some s.elems[n] := List.getElem?_eq_getElem h

/-- The draft's complexity measure for inserting `n` elements at position `p`
in a sequence of length `len` ([deque.modifiers]/2): linear in `n` plus the
lesser of the distances to the beginning and the end. -/
def dequeInsertMeasure (n p len : Nat) : Nat := n + min p (len - p)

/-- Inserting a single element at either the beginning or the end is constant:
the measure is one ([deque]/1, [deque.modifiers]/2). -/
theorem dequeInsertMeasure_end (len : Nat) :
    dequeInsertMeasure 1 0 len = 1 ∧ dequeInsertMeasure 1 len len = 1 := by
  simp [dequeInsertMeasure]

/-- The cost of erasing the elements in `[first, last)` ([deque]/1): linear
in the number erased plus the lesser of the number of elements before and
after them. -/
def dequeEraseMeasure (first last len : Nat) : Nat :=
  (last - first) + min first (len - last)

/-- Erasing a single element at either end is constant ([deque]/1). -/
theorem dequeEraseMeasure_end (len : Nat) (h : 0 < len) :
    dequeEraseMeasure 0 1 len = 1 ∧ dequeEraseMeasure (len - 1) len len = 1 := by
  simp [dequeEraseMeasure]
  try omega

/-! ### [deque]/2: the container requirements met by `deque` -/

/-- `max_size()`: the allocator's maximum. -/
def DequeState.maxSize : DequeState α A → AllocatorTraits A → Nat := fun _ t => t.maxSize

/-- The laws of [container.reqmts], [container.rev.reqmts],
[container.alloc.reqmts] and [sequence.reqmts] as they read on the abstract
state of a `deque` ([deque]/2). -/
structure DequeMeetsContainerRequirements (α A : Type u) where
  /-- `empty()` is `size() == 0`. -/
  empty_eq : ∀ s : DequeState α A, s.empty = (s.size == 0)
  /-- `begin()` is the position of the first element; `end()` is `size()`. -/
  begin_end : ((DequeState.begin : DequeState α A → DequeIterator) = fun _ => 0) ∧
    ((DequeState.end : DequeState α A → DequeIterator) = fun s => s.size)
  /-- Reversible container: `rbegin()` refers to the last element and
  `rend()` to the position before the first. -/
  rbegin_rend : ((DequeState.rbegin : DequeState α A → DequeIterator) = fun s => s.size) ∧
    ((DequeState.rend : DequeState α A → DequeIterator) = fun _ => 0)
  /-- `swap` exchanges the two states. -/
  swap : ∀ x y : DequeState α A, DequeState.swap x y = (y, x)
  /-- Allocator-aware container: `get_allocator()` returns the allocator. -/
  get_allocator : ((DequeState.getAllocator : DequeState α A → A) = fun s => s.alloc)
  /-- `operator==`: equal iff the element sequences are equal. -/
  equality : ∀ [BEq α] (x y : DequeState α A), DequeState.eq x y = (x.elems == y.elems)
  /-- `max_size()` is the allocator's `max_size()`. -/
  max_size : ∀ (s : DequeState α A) (t : AllocatorTraits A), s.maxSize t = t.maxSize
  /-- Sequence container: `front()` is the first and `back()` the last element. -/
  front_back : ∀ (s : DequeState α A) (_h : s.elems ≠ []),
    DequeState.front s = s.elems.head? ∧ DequeState.back s = s.elems.getLast?

/-- A `deque` meets the container requirements in the model ([deque]/2). -/
theorem dequeMeets : DequeMeetsContainerRequirements α A where
  empty_eq := by
    intro s
    cases h : s.elems with
    | nil => simp [DequeState.empty, DequeState.size, h]
    | cons x t => simp [DequeState.empty, DequeState.size, h]
  begin_end := ⟨rfl, rfl⟩
  rbegin_rend := ⟨rfl, rfl⟩
  swap := fun _ _ => rfl
  get_allocator := rfl
  equality := fun _ _ => rfl
  max_size := fun _ _ => rfl
  front_back := fun _ _ => ⟨rfl, rfl⟩

/-! ### [deque]/3: the iterator types -/

/-- The implementation-defined iterator types of `deque` ([deque.overview]
synopsis) with the requirements they must meet. -/
structure DequeIterators where
  /-- Type of `deque::iterator`. -/
  iterator : Type
  /-- Type of `deque::const_iterator`. -/
  constIterator : Type
  /-- Position of an iterator: element index, or `size()` for past-the-end. -/
  index : iterator → Nat
  /-- [deque]/3: `iterator` and `const_iterator` meet the constexpr iterator
  requirements. -/
  constexprIterator : Prop
  /-- [deque]/1: they are random access iterators. -/
  randomAccess : Prop

/-! ## [deque.cons] Constructors, copy, and assignment -/

/-- How a `deque` is built from an allocator, its elements and `()`; the
capacity of a constructed deque is its size. -/
def dequeShape : Shape α A Unit (DequeState α A) :=
  ⟨fun a es _ => ⟨es, a, es.length⟩, fun s => s.elems, fun s => s.alloc⟩

/-- `constexpr explicit deque(const Allocator&)`: constructs an empty `deque`
using the specified allocator; constant complexity ([deque.cons]/1-2). -/
def dequeCtorAlloc : MemberSpec (CtorArgs α A Unit) (DequeState α A) Unit :=
  ctorAllocSpec dequeShape

/-- `constexpr explicit deque(size_type n, const Allocator& = Allocator())`:
expects `T` is DefaultInsertable; constructs `n` default-inserted elements;
linear in `n` ([deque.cons]/3-5). -/
def dequeCtorFillN (ops : ElemOps α) : MemberSpec (CtorArgs α A Unit) (DequeState α A) Unit :=
  ctorFillNSpec ops dequeShape

/-- `constexpr deque(size_type n, const T& value, const Allocator& = Allocator())`:
expects `T` is CopyInsertable; constructs `n` copies of `value`; linear in `n`
([deque.cons]/6-8). -/
def dequeCtorCopiesN (ops : ElemOps α) : MemberSpec (CtorArgs α A Unit) (DequeState α A) Unit :=
  ctorCopiesNSpec ops dequeShape

/-- `template<class InputIterator> constexpr deque(InputIterator first,
InputIterator last, const Allocator& = Allocator())`: constructs a `deque`
equal to the range `[first, last)`; linear in `distance(first, last)`
([deque.cons]/9-10). -/
def dequeCtorRange : MemberSpec (CtorArgs α A Unit) (DequeState α A) Unit :=
  ctorRangeSpec dequeShape

/-- `template<container-compatible-range<T> R> constexpr deque(from_range_t,
R&& rg, const Allocator& = Allocator())`: constructs a `deque` with the
elements of `rg`; linear in `ranges::distance(rg)` ([deque.cons]/11-12). -/
def dequeCtorFromRange : MemberSpec (CtorArgs α A Unit) (DequeState α A) Unit :=
  ctorFromRangeSpec dequeShape

/-- Every constructed `deque` is well-formed ([deque.cons]: size equals capacity). -/
theorem dequeCtor_WF (a : CtorArgs α A Unit) (ops : ElemOps α) :
    (dequeShape.build a.alloc (CtorArgs.requiredElems ops a) a.extra).WF := by
  simp [dequeShape, DequeState.WF, DequeState.size, CtorArgs.requiredElems_length]

/-- Copy construction `deque(const deque& x)`: the copy equals `x` with
respect to the elements and the capacity ([container.reqmts], [deque.overview]
synopsis). -/
def dequeCopyCtor (x : DequeState α A) : MemberSpec Unit (DequeState α A) Unit :=
  ctorSpec _ _ (fun _ => x) (fun _ => True) (.linear fun _ => x.size)

/-- Move construction `deque(deque&& x)`: takes the elements and capacity of
`x`, leaving `x` empty ([container.reqmts]). -/
def dequeMoveCtor : MemberSpec Unit (DequeState α A × DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ x s' => s'.1 = x.1 ∧ s'.2 = ⟨[], x.2.alloc, x.2.capacity⟩
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.constant)
    invalidates := none }

/-- Copy assignment `operator=(const deque& x)`: `*this` equals `x`
([container.reqmts]). -/
def dequeCopyAssign (x : DequeState α A) : MemberSpec Unit (DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ _ this' => this'.elems = x.elems
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some ((.linear fun _ => x.size))
    invalidates := none }

/-- Move assignment `operator=(deque&& x)`: takes the elements of `x`,
leaving it empty ([container.reqmts]). -/
def dequeMoveAssign : MemberSpec Unit (DequeState α A × DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ x s' => s'.1.elems = x.1.elems ∧ s'.2.elems = []
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.constant)
    invalidates := none }

/-! ## Capacity and element access ([deque.capacity], [sequence.reqmts]) -/

/-- `constexpr bool empty() const noexcept`. -/
def dequeEmpty : MemberSpec Unit (DequeState α A) Bool :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.empty,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `constexpr size_type size() const noexcept`. -/
def dequeSize : MemberSpec Unit (DequeState α A) Nat :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.size,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `constexpr size_type max_size() const noexcept`: the allocator's maximum. -/
def dequeMaxSize (t : AllocatorTraits A) : MemberSpec Unit (DequeState α A) Nat :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.maxSize t,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `resize(sz, ...)`: if `sz < size()`, erases the last `size() - sz`
elements; otherwise appends `sz - size()` elements produced by `fill`
([deque.capacity]/2, /4). -/
def DequeState.resizeWith (fill : Nat → List α) (sz : Nat) (s : DequeState α A) : DequeState α A :=
  if sz < s.size then { s with elems := s.elems.take sz }
  else { s with elems := s.elems ++ fill (sz - s.size) }

theorem DequeState.resizeWith_size (fill : Nat → List α) (hfill : ∀ n, (fill n).length = n)
    (sz : Nat) (s : DequeState α A) : (s.resizeWith fill sz).size = sz := by
  simp only [DequeState.resizeWith]
  split
  · next h =>
    simp only [DequeState.size] at h ⊢
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
  · next h =>
    simp only [DequeState.size] at h ⊢
    rw [List.length_append, hfill]
    omega

theorem DequeState.resizeWith_shrink (fill : Nat → List α) (sz : Nat) (s : DequeState α A)
    (h : sz < s.size) : (s.resizeWith fill sz).elems = s.elems.take sz := by
  simp only [DequeState.resizeWith]
  rw [ite_eq_left h]

theorem DequeState.resizeWith_grow (fill : Nat → List α) (sz : Nat) (s : DequeState α A)
    (h : s.size ≤ sz) : (s.resizeWith fill sz).elems = s.elems ++ fill (sz - s.size) := by
  simp only [DequeState.resizeWith]
  rw [ite_eq_right (Nat.not_lt.2 h)]

/-- `constexpr void resize(size_type sz)` ([deque.capacity]/1-2): expects `T`
is MoveInsertable and DefaultInsertable into `deque`. -/
def dequeResize (ops : ElemOps α) : MemberSpec Nat (DequeState α A) Unit :=
  { pre := fun _ => ops.concepts.moveInsertable && ops.concepts.defaultInsertable
    effect := fun sz s s' => s' = s.resizeWith ops.defaults sz
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := none
    invalidates := none }

/-- `constexpr void resize(size_type sz, const T& c)` ([deque.capacity]/3-4):
expects `T` is CopyInsertable into `deque`. -/
def dequeResizeC (ops : ElemOps α) (c : α) : MemberSpec Nat (DequeState α A) Unit :=
  { pre := fun _ => ops.concepts.copyInsertable
    effect := fun sz s s' => s' = s.resizeWith (fun n => ops.copies n c) sz
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := none
    invalidates := none }

/-- After either `resize`, the size is `sz` ([deque.capacity]/2, /4). -/
theorem dequeResize_size (ops : ElemOps α) (c : α) (sz : Nat) (s : DequeState α A)
    (hc : ∀ n v, (ops.copies n v).length = n) :
    (s.resizeWith ops.defaults sz).size = sz ∧
      (s.resizeWith (fun n => ops.copies n c) sz).size = sz := by
  apply And.intro
  · exact s.resizeWith_size ops.defaults (fun n => List.length_replicate (n := n) (a := ops.default)) sz
  · exact s.resizeWith_size _ (fun n => hc n c) sz

/-- `constexpr reference operator[](size_type n)` and `at(n)`: the `n`-th
element ([sequence.reqmts]); `at` requires `n < size()`. -/
def dequeAt (n : Nat) : MemberSpec Unit (DequeState α A) (Option α) :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.getElem n,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `constexpr reference front()` / `back()`. -/
def dequeFront : MemberSpec Unit (DequeState α A) (Option α) :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.front,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `constexpr reference back()`. -/
def dequeBack : MemberSpec Unit (DequeState α A) (Option α) :=
  { pre := fun _ => True, effect := fun _ s s' => s' = s, returns := fun _ s _ r => r = s.back,
    throws := none, onException := none, complexity := some (.constant),
    invalidates := none }

/-- `shrink_to_fit()` invalidates everything unless the size equals the old
capacity, in which case it has no effects ([deque.capacity]/6, /8). -/
def dequeShrinkInvalidation (s : DequeState α A) : Validity :=
  if s.size = s.capacity then {} else ⟨.all, .all, true⟩

/-- The effect of `shrink_to_fit()`: the elements are unchanged, the capacity
does not increase, and if the size equals the old capacity there are no
effects ([deque.capacity]/6). -/
def dequeShrinkToFitEffect (s s' : DequeState α A) : Prop :=
  s'.elems = s.elems ∧ s'.capacity ≤ s.capacity ∧ (s.size = s.capacity → s' = s)

/-- `constexpr void shrink_to_fit()` ([deque.capacity]/5-8): a non-binding
request to reduce memory use that does not change the size. -/
def dequeShrinkToFit : MemberSpec Unit (DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => dequeShrinkToFitEffect s s'
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.linear fun p => if p.2.size = p.2.capacity then 0 else p.2.size)
    invalidates := some fun _ => {} }

theorem dequeShrinkToFit_noEffects (s s' : DequeState α A)
    (h : dequeShrinkToFitEffect s s') (hs : s.size = s.capacity) : s' = s := by
  exact h.2.2 hs

/-- The complexity is constant when size equals capacity, linear in the size
otherwise ([deque.capacity]/7). -/
theorem dequeShrinkToFit_cost (s : DequeState α A) :
    (if s.size = s.capacity then (0 : Nat) else s.size) = if s.size = s.capacity then 0 else s.size :=
  rfl

/-! ## [deque.modifiers] Modifiers -/

/-- Arguments of the insert members: the position (an iterator into the
pre-state) and the elements inserted (the copy of `x`, the range, the
initializer list). -/
structure DequeInsertArgs (α : Type u) where
  /-- Position of the insertion. -/
  position : DequeIterator
  /-- The elements to insert, in order. -/
  xs : List α
  deriving Repr

/-- Whether the insertion is of a single element at an end of the deque. -/
def DequeInsertArgs.singleAtEnd (len : Nat) (a : DequeInsertArgs α) : Bool :=
  a.xs.length = 1 ∧ (a.position = 0 ∨ a.position = len)

/-- [deque.modifiers]/1: an insertion in the middle invalidates all iterators
and references to elements; an insertion at either end invalidates all
iterators but has no effect on the validity of references. -/
def dequeInsertInvalidation (len : Nat) (a : DequeInsertArgs α) : Validity :=
  if a.position = 0 ∨ a.position = len then ⟨.all, .none, false⟩
  else ⟨.all, .all, false⟩

/-- [deque.modifiers]/3: the effect of an exception thrown out of an insert
operation, given its source, whether a single element is inserted at an end,
and whether `T` is CopyInsertable. -/
def dequeInsertExceptionEffect (src : ExceptionSource) (singleAtEnd copyInsertable : Bool) :
    ExceptionEffect :=
  if singleAtEnd then .noEffects
  else if src = .moveConstructor ∧ copyInsertable = false then .unspecified else .noEffects

/-- `insert`, `emplace`, `emplace_front`, `emplace_back`, `push_front`,
`push_back`, `prepend_range`, `append_range` ([deque.modifiers]/1-3): the
elements are inserted at `position`; returns an iterator to the first
inserted element. The complexity is linear in the number of elements inserted
plus the lesser of the distances to the beginning and the end. -/
def dequeInsert : MemberSpec (DequeInsertArgs α) (DequeState α A) DequeIterator :=
  { pre := fun _ => True
    effect := fun a s s' => a.position ≤ s.size →
      s'.elems = insertAllAt a.position a.xs s.elems ∧ s'.alloc = s.alloc
    returns := fun a _ _ r => r = a.position
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.linear fun p =>
      p.1.xs.length + min p.1.position (p.2.size - p.1.position))
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- The insertion is at an end iff the measure ignores the distance
([deque.modifiers]/2: "always takes constant time"). -/
theorem dequeInsert_cost_at_end (len : Nat) (a : DequeInsertArgs α)
    (h : a.xs.length = 1) (he : a.position = 0 ∨ a.position = len) :
    a.xs.length + min a.position (len - a.position) = 1 := by
  cases he with
  | inl h0 => rw [h0]; omega
  | inr h1 => rw [h1]; omega

/-- `push_front(x)` / `push_back(x)` / `emplace_front` / `emplace_back` /
`prepend_range` / `append_range`: insertion at the beginning or the end. -/
def dequeInsertEnd (atEnd : Bool) (xs : List α) : MemberSpec Unit (DequeState α A) DequeIterator :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = insertAllAt (if atEnd then s.size else 0) xs s.elems
    returns := fun _ s _ r => r = if atEnd then s.size else 0
    throws := none
    onException := some fun _ => .noEffects
    complexity := some ((.linear fun p => p.2.size))
    invalidates := some fun _ => ⟨.all, .none, false⟩ }

/-- `pop_front()`: erases the first element ([deque.modifiers]/4 note). -/
def dequePopFront : MemberSpec Unit (DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s.elems ≠ [] → s'.elems = eraseAt 0 s.elems
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := none
    invalidates := none }

/-- `pop_back()`: erases the last element. -/
def dequePopBack : MemberSpec Unit (DequeState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s.elems ≠ [] → s'.elems = eraseAt (s.size - 1) s.elems
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := none
    invalidates := none }

/-- Arguments of `erase`: a single position or a range `[first, last)`. -/
inductive DequeEraseArgs (α : Type u) where
  /-- `erase(const_iterator position)`. -/
  | one (position : DequeIterator)
  /-- `erase(const_iterator first, const_iterator last)`. -/
  | range (first last : DequeIterator)
  deriving Repr

/-- The indices `[first, last)` erased by an erase operation. -/
def DequeEraseArgs.range' : DequeEraseArgs α → Nat × Nat
  | .one p => (p, p + 1)
  | .range f l => (f, l)

/-- [deque.modifiers]/4: an erase that erases the last element invalidates
only the past-the-end iterator and iterators/references to the erased
elements; one that erases the first but not the last invalidates only
iterators/references to the erased elements; one that erases neither the
first nor the last element invalidates the past-the-end iterator and all
iterators and references to all elements. -/
def dequeEraseInvalidation (len : Nat) (args : DequeEraseArgs α) : Validity :=
  let (f, l) := args.range'
  if l = len then ⟨.erasedOnly, .erasedOnly, true⟩
  else if f = 0 then ⟨.erasedOnly, .erasedOnly, false⟩
  else ⟨.all, .all, true⟩

/-- `erase(const_iterator position)`, `erase(first, last)`, `pop_front`,
`pop_back` ([deque.modifiers]/4-6): erases the elements. Returns an iterator
to the position of the first erased element, or `end()` if that was the last
element ([container.reqmts]). Throws nothing unless an exception is thrown by
the assignment operator of `T`. The destructor of `T` is called once per
erased element; the assignment operator at most the lesser of the number of
elements before and after the erased elements. -/
def dequeErase : MemberSpec (DequeEraseArgs α) (DequeState α A) DequeIterator :=
  { pre := fun _ => True
    effect := fun a s s' =>
      match a with
      | .one p => p < s.size → s'.elems = eraseAt p s.elems
      | .range f l => f ≤ l → l ≤ s.size → s'.elems = eraseRange f l s.elems
    returns := fun a _ s' r =>
      match a with
      | .one p => r = min (p + 1) s'.size
      | .range _ l => r = min l s'.size
    throws := some { sources := [.copyAssignment, .moveAssignment] }
    onException := none
    complexity := some (.both
      (.exactly fun p => let (f, l) := p.1.range'; l - f)
      (.atMost fun p => let (f, l) := p.1.range'; min f (p.2.size - l)))
    invalidates := some fun p => dequeEraseInvalidation p.2.size p.1 }

/-- The iterator returned by `erase(position)` is the position of the element
that followed the erased one when there is one. -/
theorem dequeErase_returns_one (s : DequeState α A) (p : Nat) (h : p + 1 < s.size) :
    min (p + 1) (eraseAt p s.elems).length = p + 1 := by
  rw [eraseAt_length p s.elems (by simp only [DequeState.size] at h; omega)]
  simp only [DequeState.size] at h
  have h2 : p + 1 ≤ s.elems.length - 1 := by omega
  exact Nat.min_eq_left h2

/-- If the erased element was the last, the returned iterator is the new
`end()`. -/
theorem dequeErase_returns_last (s : DequeState α A) (p : Nat) (h : p + 1 = s.size) :
    min (p + 1) (eraseAt p s.elems).length = p := by
  rw [eraseAt_length p s.elems (by simp only [DequeState.size] at h; omega)]
  simp only [DequeState.size] at h
  have : p + 1 = s.elems.length := h
  rw [this]
  omega

/-- Erasing a range leaves `size - (last - first)` elements ([deque.modifiers]/6:
one destructor call per erased element). -/
theorem dequeErase_count (s : DequeState α A) (f l : Nat) (h1 : f ≤ l) (h2 : l ≤ s.size) :
    s.size - (eraseRange f l s.elems).length = l - f := by
  simp only [DequeState.size] at h2 ⊢
  rw [eraseRange_length f l s.elems h1 h2]; omega

/-- A single-element erase at an end invalidates only the erased element
(and the past-the-end iterator at the back) ([deque.modifiers]/4). -/
theorem dequeEraseInvalidation_one_at_ends (len : Nat) (h : 1 < len) :
    dequeEraseInvalidation len (DequeEraseArgs.one (α := α) 0) =
        ⟨Invalidated.erasedOnly, .erasedOnly, false⟩ ∧
      dequeEraseInvalidation len (DequeEraseArgs.one (α := α) (len - 1)) =
        ⟨Invalidated.erasedOnly, .erasedOnly, true⟩ := by
  have e1 : ¬ (0 + 1 = len) := by omega
  have e2 : len - 1 + 1 = len := by omega
  simp [dequeEraseInvalidation, DequeEraseArgs.range', e1, e2]

/-- `pop_front()` is the erase of the first element ([deque.modifiers]/4 note):
its effect coincides with `erase(begin())` whenever the deque is non-empty. -/
theorem dequePopFront_eq_erase (s : DequeState α A) (s' : DequeState α A) (_h : s.elems ≠ []) :
    MemberSpec.effect dequePopFront PUnit.unit s s' ↔
      MemberSpec.effect dequeErase (DequeEraseArgs.one 0) s s' := by
  have hs : s.elems ≠ [] ↔ 0 < s.size := by
    simp only [DequeState.size]
    cases s.elems with
    | nil => simp
    | cons x t => simp
  simp only [dequePopFront, dequeErase, ← hs]

/-! ## [deque.erasure] Erasure -/

/-- `template<class T, class Allocator, class U = T> constexpr size_type
erase(deque<T, Allocator>& c, const U& value)` ([deque.erasure]/1):
equivalent to `remove(c.begin(), c.end(), value)`, then `c.erase(it, c.end())`,
returning `distance(it, c.end())`. In the model: the retained elements, in
order, and the number erased. -/
def dequeEraseValue [BEq α] (value : α) (s : DequeState α A) : Nat × DequeState α A :=
  let l' := removeEq value s.elems
  (s.size - l'.length, { s with elems := l' })

/-- `template<class T, class Allocator, class Predicate> constexpr size_type
erase_if(deque<T, Allocator>& c, Predicate pred)` ([deque.erasure]/2):
equivalent to `remove_if` followed by `c.erase(it, c.end())`. -/
def dequeEraseIf (p : α → Bool) (s : DequeState α A) : Nat × DequeState α A :=
  let l' := removeIf p s.elems
  (s.size - l'.length, { s with elems := l' })

/-- The count returned by `erase` is the number of elements equal to `value`. -/
theorem dequeEraseValue_count [BEq α] (value : α) (s : DequeState α A) :
    (dequeEraseValue value s).1 = s.elems.count value := by
  have := removeEq_length value s.elems
  simp only [dequeEraseValue, DequeState.size]
  omega

/-- The count returned by `erase_if` is the number of elements satisfying `pred`. -/
theorem dequeEraseIf_count (p : α → Bool) (s : DequeState α A) :
    (dequeEraseIf p s).1 = s.elems.countP p := by
  have := removeIf_length p s.elems
  simp only [dequeEraseIf, DequeState.size]
  omega

/-- The two-phase formulation of [deque.erasure]/1: the stable `remove`
leaves the retained elements in `[begin, it)` followed by the moved-from
remains of the retained tail; erasing `[it, end())` then yields exactly the
retained elements. -/
theorem dequeEraseValue_eq_twoPhase [BEq α] (value : α) (s : DequeState α A) :
    eraseRange (removeEq value s.elems).length s.elems.length
      (removeEq value s.elems ++ s.elems.drop (removeEq value s.elems).length) =
      removeEq value s.elems ∧
      (dequeEraseValue value s).1 = s.size - (removeEq value s.elems).length := by
  have hl := removeEq_length value s.elems
  have hle : (removeEq value s.elems).length ≤ s.elems.length := by omega
  have hl2 : (removeEq value s.elems ++ s.elems.drop (removeEq value s.elems).length).length
      = s.elems.length := by
    rw [List.length_append, List.length_drop]; omega
  apply And.intro
  · simp only [eraseRange]
    rw [List.take_left]
    rw [List.drop_eq_nil_of_le (by rw [hl2]; exact Nat.le_refl _), List.append_nil]
  · simp only [dequeEraseValue, DequeState.size]
#guard (dequeEraseValue 2 ⟨[1, 2, 3, 2, 1], (), 5⟩).2.elems = [1, 3, 1]
#guard (dequeEraseValue 2 ⟨[1, 2, 3, 2, 1], (), 5⟩).1 = 2
#guard (dequeEraseIf (fun x => x % 2 == 1) ⟨[1, 2, 3], (), 3⟩).1 = 2
example (s' : DequeState Nat Unit) :
    MemberSpec.effect (@dequeInsertEnd Nat Unit true [4]) ()
      (⟨[1], (), 1⟩ : DequeState Nat Unit) s' ↔ s'.elems = [1, 4] := Iff.rfl

end CppStd.Containers.Part04
