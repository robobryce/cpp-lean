/-
Copyright (c) 2026 The C++ Standards Committee formalization contributors.
SPDX-License-Identifier: CC-BY-NC-SA-4.0

Formalization of [forward.list] (N4950 \S25.3.9): the class template
`std::forward_list`, its synopsis [forward.list.syn], overview
[forward.list.overview], constructors and assignment [forward.list.cons],
iterators [forward.list.iter], element access [forward.list.access],
modifiers [forward.list.modifiers], list operations [forward.list.ops] and
the free erasure functions [forward.list.erasure].

A `forward_list` is a singly linked list: there is no `size()` member and no
random access, but insertion and erasure anywhere are constant time once the
predecessor position is known. Because there is no constant-time way to reach
the predecessor of the first element of interest, `erase_after` and
`splice_after` operate on fully-open ranges `(position, last)`, not semi-open
ones ([forward.list.overview]/3).

The model represents a `forward_list<T, Allocator>` as a `List T` of elements
plus the allocator. Iterators are modelled by `FLPos`: `beforeBegin` is the
non-dereferenceable `before_begin()` iterator, and `at i` denotes the
`i`-th element (so `at s.elems.length` is `end()`). Members are `MemberSpec`s
whose `effect`/`returns` fields state the \effects and \returns clauses, with
`throws`, `onException`, `complexity` and `invalidates` for \throws, the
exception guarantee, \complexity and the iterator/reference validity remarks.
-/
import CppStd.Containers.Part04.Common
import CppStd.Containers.Part04.Constructors

namespace CppStd.Containers.Part04

universe u v

/-! ## [forward.list.syn] Header `<forward_list>` synopsis -/

/-- The state of a `forward_list<T, Allocator>`: the elements in order and the
allocator. There is deliberately no cached size ([forward.list.overview]/2:
`size()` is not provided). -/
structure ForwardListState (α A : Type u) where
  /-- The elements, in order. -/
  elems : List α
  /-- The allocator. -/
  alloc : A

/-! ## [forward.list.overview] Overview -/

/-- Iterators into a `forward_list`. `beforeBegin` is the non-dereferenceable
iterator returned by `before_begin()`; `at i` denotes the `i`-th element, and
`at l.length` is `end()`. -/
inductive FLPos where
  | beforeBegin
  | at (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The insertion index denoted by a position: `before_begin()` inserts at
index 0; `at i` denotes insertion after the `i`-th element. -/
def FLPos.index : FLPos → Nat
  | .beforeBegin => 0
  | .at i => i + 1

/-- Incrementing an iterator: `++before_begin()` is `begin()`; `++at i` is
`at (i+1)` ([forward.list.iter]/2). -/
def FLPos.succ : FLPos → FLPos
  | .beforeBegin => .at 0
  | .at i => .at (i + 1)

theorem FLPos.succ_beforeBegin : FLPos.succ .beforeBegin = .at 0 := rfl

/-- `before_begin() == end()` is `false`, for every list
([forward.list.iter]/3). -/
theorem FLPos.index_beforeBegin : FLPos.beforeBegin.index = 0 := rfl

theorem FLPos.index_at (i : Nat) : (FLPos.at i).index = i + 1 := rfl

theorem FLPos.beforeBegin_ne_end (s : ForwardListState α A) :
    FLPos.beforeBegin ≠ FLPos.at s.elems.length := by
  intro h
  cases h

/-- A position is dereferenceable in `s` when it denotes an element. -/
def FLPos.Deref (p : FLPos) (s : ForwardListState α A) : Prop :=
  match p with
  | .beforeBegin => False
  | .at i => i < s.elems.length

/-- `position` is `before_begin()` or a dereferenceable iterator in
`[begin(), end())` — the precondition of `insert_after`, `emplace_after` and
`splice_after`. -/
def FLPos.ValidInsertPos (p : FLPos) (s : ForwardListState α A) : Prop :=
  p = .beforeBegin ∨ p.Deref s

/-- The requirements of [forward.list.overview]: a forward list meets the
container requirements except that `size()` is not provided and `operator==`
is linear, meets the allocator-aware container requirements, provides `assign`
and most of the optional sequence container requirements, and its iterators
meet the constexpr iterator requirements. -/
structure ForwardListMeetsContainerRequirements (F : Type u → Type v → Type u)
    (It : Type → Type v) where
  /-- No `size()` member is provided ([forward.list.overview]/2). -/
  noSizeMember : Bool
  /-- `operator==` has linear complexity ([forward.list.overview]/2). -/
  operatorEqComplexity : Cost (F α A)
  /-- `iterator` and `const_iterator` meet the constexpr iterator
  requirements ([forward.list.overview]/4). -/
  constexprIterators : Bool
  /-- `erase_after` and `splice_after` take fully-open ranges
  ([forward.list.overview]/3). -/
  fullyOpenRanges : Bool

/-- A `forward_list` is a container with constant-time insertion and erasure
anywhere (given the predecessor), no random access, and intended to have zero
space or time overhead relative to a hand-written C-style singly linked list
([forward.list.overview]/1). -/
def forwardListOverview : ForwardListMeetsContainerRequirements
    (fun α _ => ForwardListState α A) (fun _ => FLPos) :=
  { noSizeMember := false
    operatorEqComplexity := .linear fun s => s.elems.length
    constexprIterators := true
    fullyOpenRanges := true }

/-- The length of the sequence: `distance(begin(), end())`, computed in
linear time since no size is stored. -/
def ForwardListState.length (s : ForwardListState α A) : Nat := s.elems.length

/-- `constexpr bool empty() const noexcept`. -/
def ForwardListState.empty (s : ForwardListState α A) : Bool := s.elems.isEmpty

/-- `constexpr size_type max_size() const noexcept`: the allocator's maximum,
`allocator_traits<Allocator>::max_size()`. -/
def ForwardListState.maxSize (t : AllocatorTraits A) (_s : ForwardListState α A) : Nat :=
  t.maxSize

/-- `constexpr bool operator==(const forward_list&, const forward_list&)`:
element-wise equality, linear in the length ([forward.list.overview]/2). -/
def ForwardListState.eq [BEq α] (s t : ForwardListState α A) : Bool :=
  s.elems == t.elems

theorem forwardList_empty_iff (s : ForwardListState α A) : s.empty = true ↔ s.elems = [] := by
  cases h : s.elems with
  | nil => simp [ForwardListState.empty, h]
  | cons x t => simp [ForwardListState.empty, h]

/-! ## [forward.list.cons] Constructors, copy, and assignment -/

def forwardListShape : Shape α A Unit (ForwardListState α A) :=
  { build := fun a elems _ => ⟨elems, a⟩, elems := ForwardListState.elems,
    alloc := ForwardListState.alloc }

/-- `constexpr explicit forward_list(const Allocator&)`: constructs an empty
list with the given allocator. Constant complexity ([forward.list.cons]/1). -/
def forwardListCtorAlloc : MemberSpec (CtorArgs α A Unit) (ForwardListState α A) Unit :=
  ctorAllocSpec forwardListShape

/-- `constexpr explicit forward_list(size_type n, const Allocator&)`:
`n` default-inserted elements; linear in `n`. Requires `T` to be
`DefaultInsertable` ([forward.list.cons]/2). -/
def forwardListCtorFillN (ops : ElemOps α) : MemberSpec (CtorArgs α A Unit) (ForwardListState α A) Unit :=
  ctorFillNSpec ops forwardListShape

/-- `constexpr forward_list(size_type n, const T& value, const Allocator&)`:
`n` copies of `value`; linear in `n`. Requires `T` to be `CopyInsertable`
([forward.list.cons]/3). -/
def forwardListCtorCopiesN (ops : ElemOps α) : MemberSpec (CtorArgs α A Unit) (ForwardListState α A) Unit :=
  ctorCopiesNSpec ops forwardListShape

/-- `template<class InputIterator> constexpr forward_list(InputIterator first,
InputIterator last, const Allocator&)`: the list equals the range
`[first, last)`; linear in `distance(first, last)` ([forward.list.cons]/4). -/
def forwardListCtorRange : MemberSpec (CtorArgs α A Unit) (ForwardListState α A) Unit :=
  ctorRangeSpec forwardListShape

/-- `template<container-compatible-range<T> R> constexpr forward_list(from_range_t, R&&,
const Allocator&)`: the elements of `rg`; linear in `ranges::distance(rg)`
([forward.list.cons]/5). -/
def forwardListCtorFromRange : MemberSpec (CtorArgs α A Unit) (ForwardListState α A) Unit :=
  ctorFromRangeSpec forwardListShape

/-- `constexpr forward_list(const forward_list& x)`: a copy, with a copy of
the allocator (container.requirements). -/
def forwardListCopyCtor (ops : ElemOps α) (x : ForwardListState α A)
    (a : A) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ _ s' => s'.elems = x.elems.map ops.copy ∧
        s'.alloc = a
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .copyConstructor)
    onException := none
    complexity := some (.map Prod.fst (.linear fun _ => x.elems.length))
    invalidates := none }

/-- `constexpr forward_list(forward_list&& x)`: steals the elements of `x`,
which is left empty (container.requirements). -/
def forwardListMoveCtor (x : ForwardListState α A) (a : A) :
    MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ _ s' => s' = ⟨x.elems, a⟩
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .moveConstructor)
    onException := none
    complexity := some .constant
    invalidates := none }

/-- `constexpr forward_list& operator=(const forward_list& x)` and
`operator=(forward_list&& x)` (the latter `noexcept` if the allocator is
always equal): the assignment operators required by the container
requirements. -/
def forwardListAssign (ops : ElemOps α) (x : ForwardListState α A)
    (a : A) : MemberSpec PUnit (ForwardListState α A) (ForwardListState α A) :=
  { pre := fun _ => True
    effect := fun _ _ s' => s'.elems = x.elems.map ops.copy ∧
        s'.alloc = a
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .copyAssignment)
    onException := none
    complexity := some (.linear fun _ => x.elems.length)
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `template<class InputIterator> constexpr void assign(InputIterator first,
InputIterator last)` and `template<container-compatible-range<T> R> constexpr
void assign_range(R&& rg)`: replace the contents with the elements of the
range. -/
def forwardListAssignRange (xs : List α) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = xs ∧ s'.alloc = s.alloc
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.linear fun _ => xs.length)
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `constexpr void assign(size_type n, const T& t)`: `n` copies of `t`. -/
def forwardListAssignN (ops : ElemOps α) (n : Nat) (t : α) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = ops.copies n t ∧ s'.alloc = s.alloc
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.linear fun _ => n)
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `constexpr allocator_type get_allocator() const noexcept`: returns the
allocator with which the list was constructed. -/
def forwardListGetAllocator : MemberSpec PUnit (ForwardListState α A) A :=
  { pre := fun _ => True
    effect := fun _ _ _ => True
    returns := fun _ s _ r => r = s.alloc
    throws := none
    onException := none
    complexity := some .constant
    invalidates := none }

/-! ## [forward.list.iter] Iterators -/

/-- `constexpr iterator before_begin() noexcept`, `before_begin() const` and
`cbefore_begin()` return a non-dereferenceable iterator that, when
incremented, equals `begin()` ([forward.list.iter]/1-3). -/
theorem before_begin_succ (_s : ForwardListState α A) :
    FLPos.succ .beforeBegin = .at 0 := rfl

/-- `constexpr iterator begin() noexcept`: the first element, or `end()` for
an empty list. -/
def ForwardListState.begin (_s : ForwardListState α A) : FLPos := .at 0

/-- `constexpr iterator end() noexcept`. -/
def ForwardListState.end (s : ForwardListState α A) : FLPos := .at s.elems.length

/-- `begin() == end()` exactly when the list is empty. -/
theorem forwardList_begin_eq_end (s : ForwardListState α A) :
    s.begin = s.end ↔ s.elems = [] := by
  simp [ForwardListState.begin, ForwardListState.end]
  cases s.elems with
  | nil => simp
  | cons x t => simp

/-- `constexpr const_iterator cbefore_begin() const noexcept` is equivalent to
`const_cast<forward_list const&>(*this).before_begin()`; the specification
returns `beforeBegin` in constant time with no exceptions. -/
def forwardListCbeforeBegin : MemberSpec PUnit (ForwardListState α A) FLPos :=
  { pre := fun _ => True
    effect := fun _ _ _ => True
    returns := fun _ _ _ r => r = FLPos.beforeBegin
    throws := none
    onException := none
    complexity := some .constant
    invalidates := none }

/-- `before_begin()` and `cbefore_begin()` return the same iterator. -/
theorem forwardList_cbefore_begin_eq (s : ForwardListState α A) :
    (forwardListCbeforeBegin.returns () s s) FLPos.beforeBegin := rfl

/-! ## [forward.list.access] Element access -/

/-- `constexpr reference front()` and `front() const` return `*begin()`
([forward.list.access]/1); undefined for an empty list. -/
def ForwardListState.front (s : ForwardListState α A) : Option α := s.elems.head?

theorem forwardList_front_eq_head (s : ForwardListState α A) : s.front = s.elems.head? := rfl

/-! ## [forward.list.modifiers] Modifiers -/

/-- The general insertion shared by `emplace_front`, `push_front`,
`prepend_range`, `insert_after`, `insert_range_after` and `emplace_after`:
insert `xs` after `position`. Returns an iterator to the last inserted
element, or `position` if `xs` is empty ([forward.list.modifiers]). -/
def flInsertAfter (pos : FLPos) (xs : List α) (s : ForwardListState α A) :
    FLPos × ForwardListState α A :=
  let p := pos.index
  (if xs.isEmpty then pos else .at (p + xs.length - 1),
   { s with elems := insertAllAt p xs s.elems })

/-- Inserting `n` elements is linear in `n` and makes exactly `n` calls to a
copy or move constructor of `T` ([forward.list.modifiers]/1). -/
theorem flInsertAfter_length (pos : FLPos) (xs : List α) (s : ForwardListState α A)
    (hp : pos.ValidInsertPos s) :
    (flInsertAfter pos xs s).2.elems.length = s.elems.length + xs.length := by
  have h : pos.index ≤ s.elems.length := by
    cases hp with
    | inl h => simp [h, FLPos.index]
    | inr h =>
      cases pos
      · simp [FLPos.index]
      · rename_i i
        simp only [FLPos.Deref] at h
        show i + 1 ≤ s.elems.length
        omega
  simp only [flInsertAfter]
  rw [insertAllAt_length' _ _ _ h]

/-- Insertion does not invalidate any iterator or reference
([forward.list.modifiers]/1): the elements before the insertion point keep
their positions (for a valid insertion position, `pos.index <= length`). -/
theorem flInsertAfter_keeps_prefix (pos : FLPos) (xs : List α) (s : ForwardListState α A)
    (h : pos.index ≤ s.elems.length) :
    (flInsertAfter pos xs s).2.elems.take pos.index = s.elems.take pos.index := by
  simp only [flInsertAfter, insertAllAt, List.append_assoc]
  exact take_take_append pos.index s.elems (xs ++ List.drop pos.index s.elems) h

/-- `template<class... Args> constexpr reference emplace_front(Args&&... args)`:
inserts the new object at the beginning. -/
def forwardListEmplaceFront (x : α) : MemberSpec PUnit (ForwardListState α A) α :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = (flInsertAfter .beforeBegin [x] s).2
    returns := fun _ _ _ r => r = x
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.linear fun _ => 1)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- `constexpr void push_front(const T& x)` / `push_front(T&& x)`: inserts a
copy of `x` at the beginning. -/
def forwardListPushFront (ops : ElemOps α) (x : α) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = (flInsertAfter .beforeBegin [ops.copy x] s).2
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some .constant
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- `template<container-compatible-range<T> R> constexpr void prepend_range(R&&
rg)`: inserts a copy of each element of `rg` at the beginning of the list, in
order (the order is not reversed). -/
def forwardListPrependRange (xs : List α) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = (flInsertAfter .beforeBegin xs s).2
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.linear fun _ => xs.length)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- The order of the prepended elements is not reversed. -/
theorem forwardListPrependRange_order (xs : List α) (s : ForwardListState α A) :
    (flInsertAfter .beforeBegin xs s).2.elems = xs ++ s.elems := by
  simp only [flInsertAfter, FLPos.index, insertAllAt, List.take_zero, List.drop_zero]
  simp

/-- `constexpr void pop_front()`: as if by `erase_after(before_begin())`
([forward.list.modifiers]). -/
def forwardListPopFront : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s.elems ≠ [] → s'.elems = eraseAt 0 s.elems
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some .constant
    invalidates := some fun _ => ⟨.erasedOnly, .erasedOnly, false⟩ }

/-- `constexpr iterator insert_after(const_iterator position, const T& x)` /
`(T&& x)`: inserts a copy of `x` after `position` and returns an iterator to
the copy. `position` is `before_begin()` or dereferenceable in `[begin(),
end())`. -/
def forwardListInsertAfter (ops : ElemOps α) (pos : FLPos) (x : α) :
    MemberSpec PUnit (ForwardListState α A) FLPos :=
  { pre := fun _ => True
    effect := fun _ s s' => pos.ValidInsertPos s → s' = (flInsertAfter pos [ops.copy x] s).2
    returns := fun _ s _ r => pos.ValidInsertPos s → r = .at pos.index
    throws := none
    onException := some fun _ => .noEffects
    complexity := some .constant
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- `constexpr iterator insert_after(const_iterator position, size_type n,
const T& x)`: inserts `n` copies of `x`; returns an iterator to the last
inserted copy, or `position` if `n == 0`. -/
def forwardListInsertAfterN (ops : ElemOps α) (pos : FLPos) (n : Nat) (x : α) :
    MemberSpec PUnit (ForwardListState α A) FLPos :=
  { pre := fun _ => True
    effect := fun _ s s' => pos.ValidInsertPos s → s' = (flInsertAfter pos (ops.copies n x) s).2
    returns := fun _ s _ r => pos.ValidInsertPos s → r = (flInsertAfter pos (ops.copies n x) s).1
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both (.linear fun _ => n) (.exactly fun _ => n))
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- `template<class InputIterator> constexpr iterator insert_after(const_iterator
position, InputIterator first, InputIterator last)` and
`insert_range_after`: inserts copies of the elements of the range after
`position`; returns an iterator to the last inserted element, or `position`
if the range is empty. `first` and `last` are not iterators into `*this`
(`rg` and `*this` do not overlap). -/
def forwardListInsertAfterRange (pos : FLPos) (xs : List α) :
    MemberSpec PUnit (ForwardListState α A) FLPos :=
  { pre := fun _ => True
    effect := fun _ s s' => pos.ValidInsertPos s → s' = (flInsertAfter pos xs s).2
    returns := fun _ s _ r => pos.ValidInsertPos s → r = (flInsertAfter pos xs s).1
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both (.linear fun _ => xs.length) (.exactly fun _ => xs.length))
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- `constexpr iterator insert_after(const_iterator position, initializer_list<T>
il)` is equivalent to `insert_after(position, il.begin(), il.end())`. -/
def forwardListInsertAfterInitList (pos : FLPos) (il : List α) :
    MemberSpec PUnit (ForwardListState α A) FLPos :=
  forwardListInsertAfterRange pos il

/-- `template<class... Args> constexpr iterator emplace_after(const_iterator
position, Args&&... args)`: inserts the new object after `position` and
returns an iterator to it. -/
def forwardListEmplaceAfter (pos : FLPos) (x : α) : MemberSpec PUnit (ForwardListState α A) FLPos :=
  { pre := fun _ => True
    effect := fun _ s s' => pos.ValidInsertPos s → s' = (flInsertAfter pos [x] s).2
    returns := fun _ s _ r => pos.ValidInsertPos s → r = .at pos.index
    throws := none
    onException := some fun _ => .noEffects
    complexity := some .constant
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- The index of the element erased by `erase_after(position)`: the element
following `position`. -/
def flEraseIndex (pos : FLPos) : Nat := pos.index

/-- `constexpr iterator erase_after(const_iterator position)`: erases the
element following `position` and returns an iterator to the element following
the one erased, or `end()`. Throws nothing. -/
def flEraseAfter (pos : FLPos) (s : ForwardListState α A) : FLPos × ForwardListState α A :=
  (.at pos.index, { s with elems := eraseAt pos.index s.elems })

/-- The precondition of `erase_after(position)`: the iterator following
`position` is dereferenceable. -/
def FLPos.EraseAfterPre (pos : FLPos) (s : ForwardListState α A) : Prop :=
  pos.succ.Deref s

/-- Under the precondition, the index of the erased element is in range. -/
theorem FLPos.eraseAfterPre_lt (pos : FLPos) (s : ForwardListState α A)
    (h : pos.EraseAfterPre s) : pos.index < s.elems.length := by
  cases pos
  · exact h
  · rename_i i
    show i + 1 < s.elems.length
    exact h

theorem flEraseAfter_length (pos : FLPos) (s : ForwardListState α A)
    (h : pos.EraseAfterPre s) : (flEraseAfter pos s).2.elems.length = s.elems.length - 1 := by
  simp only [flEraseAfter]
  rw [eraseAt_length _ _ (FLPos.eraseAfterPre_lt pos s h)]

/-- Erasing the element after `before_begin()` on an empty list is
ill-formed: the precondition fails. -/
theorem flEraseAfter_pre_empty (s : ForwardListState α A) (h : s.elems = []) :
    ¬ FLPos.beforeBegin.EraseAfterPre s := by
  simp only [FLPos.EraseAfterPre, FLPos.succ, FLPos.Deref, h, List.length_nil]
  intro hc; omega

/-- The iterator returned by `erase_after(position)` is an iterator to the
element following the erased one ([forward.list.modifiers]/6). -/
theorem flEraseAfter_returns_next (pos : FLPos) (s : ForwardListState α A)
    (h : pos.EraseAfterPre s) (h2 : pos.index + 1 < s.elems.length) :
    (flEraseAfter pos s).1 = FLPos.at pos.index ∧ pos.index < (flEraseAfter pos s).2.elems.length := by
  rw [flEraseAfter_length pos s h]
  exact ⟨rfl, by omega⟩

/-- If no such element exists, the returned iterator is `end()`. -/
theorem flEraseAfter_returns_end (pos : FLPos) (s : ForwardListState α A)
    (h : pos.EraseAfterPre s) (h2 : ¬ pos.index + 1 < s.elems.length) :
    (flEraseAfter pos s).1 = (flEraseAfter pos s).2.end := by
  simp only [flEraseAfter]
  have hl := flEraseAfter_length pos s h
  simp only [flEraseAfter] at hl
  rw [eraseAt_length _ _ (FLPos.eraseAfterPre_lt pos s h)] at hl
  have hp := FLPos.eraseAfterPre_lt pos s h
  show FLPos.at pos.index = FLPos.at (eraseAt pos.index s.elems).length
  rw [eraseAt_length _ _ (FLPos.eraseAfterPre_lt pos s h), FLPos.at.injEq]
  omega

/-- Erasure invalidates only iterators and references to the erased elements
([forward.list.modifiers]/1). -/
def flEraseInvalidation : Validity := ⟨.erasedOnly, .erasedOnly, false⟩

/-- The element index of an iterator: `at i` denotes the `i`-th element and
`before_begin()` denotes the (nonexistent) position before the first. -/
def FLPos.pos : FLPos → Nat
  | .beforeBegin => 0
  | .at i => i

/-- `constexpr iterator erase_after(const_iterator position, const_iterator
last)`: erases the elements in the fully-open range `(position, last)` and
returns `last`. Throws nothing. -/
def flEraseAfterRange (pos last : FLPos) (s : ForwardListState α A) : FLPos × ForwardListState α A :=
  (last, { s with elems := eraseRange pos.index last.pos s.elems })

/-- All iterators in `(position, last)` are dereferenceable: the range is
valid, with `last` at or before `end()`. -/
def FLPos.EraseRangePre (pos last : FLPos) (s : ForwardListState α A) : Prop :=
  pos.index ≤ last.pos ∧ last.pos ≤ s.elems.length ∧ last ≠ .beforeBegin

/-- The range `(position, last)` is open at both ends: exactly the elements at
indices `pos.index ≤ k < last.pos` are erased, so `last` remains valid and is
returned. -/
theorem flEraseAfterRange_length (pos last : FLPos) (s : ForwardListState α A)
    (h : pos.EraseRangePre last s) :
    (flEraseAfterRange pos last s).2.elems.length = s.elems.length - (last.pos - pos.index) := by
  simp only [flEraseAfterRange]
  rw [eraseRange_length _ _ _ h.1 h.2.1]

/-- `erase_after(position, last)` returns `last`. -/
theorem flEraseAfterRange_returns (pos last : FLPos) (s : ForwardListState α A) :
    (flEraseAfterRange pos last s).1 = last := rfl

/-- The erased elements are exactly those strictly between `position` and
`last`: the first `pos.index` elements and the elements from `last.pos` on
are retained. -/
theorem flEraseAfterRange_retains (pos last : FLPos) (s : ForwardListState α A) :
    (flEraseAfterRange pos last s).2.elems = s.elems.take pos.index ++ s.elems.drop last.pos := rfl

/-- `constexpr void resize(size_type sz)`: erases the last elements or appends
default-inserted elements so that `distance(begin(), end()) == sz`.
Requires `T` to be `DefaultInsertable`. -/
def forwardListResize (fill : Nat → List α) (_hfill : ∀ n, (fill n).length = n)
    (sz : Nat) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = if sz < s.elems.length then s.elems.take sz
      else s.elems ++ fill (sz - s.elems.length)
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some (.linear fun p => let l := p.2.elems.length; if sz < l then l - sz else sz - l)
    invalidates := some fun p =>
      if sz < p.2.elems.length then ⟨.none, .none, false⟩ else ⟨.none, .none, false⟩ }

/-- After `resize(sz)` the length is `sz`. -/
theorem forwardListResize_length (fill : Nat → List α) (hfill : ∀ n, (fill n).length = n)
    (sz : Nat) (s s' : ForwardListState α A)
    (h : MemberSpec.effect (forwardListResize fill hfill sz) PUnit.unit s s') :
    s'.elems.length = sz := by
  simp only [forwardListResize] at h
  rw [h]
  split
  · next hl => rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hl)]
  · next hl => rw [List.length_append, hfill]; omega

/-- `constexpr void resize(size_type sz, const value_type& c)`: as `resize(sz)`
but appends copies of `c`. -/
def forwardListResizeC (ops : ElemOps α) (c : α) (sz : Nat) : MemberSpec PUnit (ForwardListState α A) Unit :=
  forwardListResize (fun n => ops.copies n c) (fun _ => List.length_replicate) sz

/-- `constexpr void clear() noexcept`: erases all elements. Does not invalidate
past-the-end iterators. -/
def forwardListClear : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = [] ∧ s'.alloc = s.alloc
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.both (.linear fun p => p.2.elems.length) (.exactly fun p => p.2.elems.length))
    invalidates := some fun _ => ⟨.all, .all, false⟩ }

/-- `constexpr void swap(forward_list&) noexcept(is_always_equal)`. -/
def forwardListSwap : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = s
    returns := fun _ _ _ _ => True
    throws := none
    onException := none
    complexity := some .constant
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-! ## [forward.list.ops] Operations -/

/-- A valid insertion position denotes an index within the sequence. -/
theorem FLPos.validInsertPos_le (pos : FLPos) (s : ForwardListState α A)
    (hp : pos.ValidInsertPos s) : pos.index ≤ s.elems.length := by
  cases hp with
  | inl h => simp [h, FLPos.index]
  | inr h =>
    cases pos
    · simp [FLPos.index]
    · rename_i i
      simp only [FLPos.Deref] at h
      show i + 1 ≤ s.elems.length
      omega

/-- `constexpr void splice_after(const_iterator position, forward_list& x)` (and
the `&&` overload): inserts the contents of `x` after `position` and `x`
becomes empty. Requires `position` to be `before_begin()` or dereferenceable
in `[begin(), end())`, equal allocators, and `addressof(x) != this`. Throws
nothing. Linear in `distance(x.begin(), x.end())`. -/
def flSpliceAll (pos : FLPos) (s x : ForwardListState α A) :
    ForwardListState α A × ForwardListState α A :=
  ({ s with elems := insertAllAt pos.index x.elems s.elems }, { x with elems := [] })

theorem flSpliceAll_other_empty (pos : FLPos) (s x : ForwardListState α A) :
    (flSpliceAll pos s x).2.elems = [] := rfl

theorem flSpliceAll_length (pos : FLPos) (s x : ForwardListState α A)
    (hp : pos.ValidInsertPos s) :
    (flSpliceAll pos s x).1.elems.length = s.elems.length + x.elems.length := by
  simp only [flSpliceAll]
  rw [insertAllAt_length' _ _ _ (FLPos.validInsertPos_le pos s hp)]

/-- The precondition of the single-element `splice_after`: the iterator
following `i` is dereferenceable in `x`. -/
def FLPos.SpliceOnePre (i : FLPos) (x : ForwardListState α A) : Prop := i.succ.Deref x

/-- `constexpr void splice_after(const_iterator position, forward_list& x,
const_iterator i)` (and `&&`): inserts the element following `i` into `*this`
after `position` and removes it from `x`. Constant complexity. Throws
nothing. -/
def flSpliceOne (pos i : FLPos) (s x : ForwardListState α A) :
    ForwardListState α A × ForwardListState α A :=
  if h : i.index < x.elems.length then
    ({ s with elems := insertAt pos.index (x.elems[i.index]'h) s.elems },
     { x with elems := eraseAt i.index x.elems })
  else (s, x)

theorem FLPos.spliceOnePre_lt (i : FLPos) (x : ForwardListState α A)
    (h : i.SpliceOnePre x) : i.index < x.elems.length := FLPos.eraseAfterPre_lt i x h

/-- Under its precondition, the single-element splice moves exactly one
element: `*this` gains one element and `x` loses one. -/
theorem flSpliceOne_length (pos i : FLPos) (s x : ForwardListState α A)
    (h : i.SpliceOnePre x) (hp : pos.ValidInsertPos s) :
    (flSpliceOne pos i s x).1.elems.length = s.elems.length + 1 ∧
      (flSpliceOne pos i s x).2.elems.length = x.elems.length - 1 := by
  simp only [flSpliceOne, dite_eq_left (FLPos.spliceOnePre_lt i x h)]
  rw [insertAt_length _ _ _ (FLPos.validInsertPos_le pos s hp), eraseAt_length _ _ (FLPos.spliceOnePre_lt i x h)]
  exact ⟨by omega, rfl⟩

/-- The moved element is the one following `i` in `x`. -/
theorem flSpliceOne_elem (pos i : FLPos) (s x : ForwardListState α A)
    (h : i.SpliceOnePre x) :
    (flSpliceOne pos i s x).1.elems = insertAt pos.index (x.elems[i.index]'(FLPos.spliceOnePre_lt i x h)) s.elems := by
  simp only [flSpliceOne, dite_eq_left (FLPos.spliceOnePre_lt i x h)]

/-- Moving the element after `i` of a list to after `i` (`position == i`)
leaves the list unchanged. -/
theorem flSpliceOne_self_at (i : Nat) (l : List α) (h : i + 1 < l.length) :
    insertAt (i + 1) (List.get l ⟨i + 1, h⟩) (eraseAt (i + 1) l) = l := by
  have h1 : i + 1 ≤ l.length := by omega
  have hm : (eraseAt (i + 1) l).length = l.length - 1 := eraseAt_length (i + 1) l h
  have hm' : i + 1 ≤ (List.take (i + 1) l ++ List.drop (i + 2) l).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [eraseAt_eq_take_drop, insertAt_eq_take_drop _ _ _ hm', take_take_append _ _ (l.drop (i + 2)) h1,
    drop_take_append _ _ (l.drop (i + 2)) h1]
  have ht : List.take (i + 2) l = List.take (i + 1) l ++ [l[i + 1]] := List.take_succ_eq_append_getElem (i := i + 1) (l := l) (by omega)
  show List.take (i + 1) l ++ [l[i + 1]] ++ List.drop (i + 2) l = l
  rw [← ht, List.take_append_drop]

/-- Splicing a single element within one list (`x` is `*this`): the element
following `i` is removed and re-inserted after `position`. When `position ==
++i` the moved element would be inserted after itself, which has the same
result as inserting it after `i`; in both cases the list is unchanged
([forward.list.ops]/6). -/
def flSpliceOneSelf (pos i : FLPos) (s : ForwardListState α A) (h : i.SpliceOnePre s) :
    ForwardListState α A :=
  have hi : i.index < s.elems.length := FLPos.spliceOnePre_lt i s h
  let moved : α := List.get s.elems ⟨i.index, hi⟩
  { s with elems := insertAt (if pos = i.succ then i else pos).index moved (eraseAt i.index s.elems) }

/-- `position == i` or `position == ++i`: the result is unchanged. -/
theorem flSpliceOneSelf_noEffect (i : Nat) (l : List α) (a : A) (h : i + 1 < l.length) :
    flSpliceOneSelf (.at i) (.at i) ⟨l, a⟩ h = ⟨l, a⟩ ∧
      flSpliceOneSelf (.at (i + 1)) (.at i) ⟨l, a⟩ h = ⟨l, a⟩ := by
  have hne : (FLPos.at i : FLPos) ≠ (FLPos.at i).succ := by intro hc; cases hc
  have heq : (FLPos.at (i + 1) : FLPos) = (FLPos.at i).succ := rfl
  have key : insertAt (FLPos.at i).index (List.get l ⟨i + 1, h⟩)
      (eraseAt (FLPos.at i).index l) = l := flSpliceOne_self_at i l h
  constructor
  · simp only [flSpliceOneSelf, ite_eq_right hne]
    show (⟨insertAt (FLPos.at i).index (List.get l ⟨i + 1, h⟩) (eraseAt (FLPos.at i).index l), a⟩ :
        ForwardListState α A) = ⟨l, a⟩
    rw [key]
  · simp only [flSpliceOneSelf, ite_eq_left heq]
    show (⟨insertAt (FLPos.at i).index (List.get l ⟨i + 1, h⟩) (eraseAt (FLPos.at i).index l), a⟩ :
        ForwardListState α A) = ⟨l, a⟩
    rw [key]

/-- `constexpr void splice_after(const_iterator position, forward_list& x,
const_iterator first, const_iterator last)` (and `&&`): inserts the elements
in the fully-open range `(first, last)` of `x` after `position` and removes
them from `x`. `position` is not an iterator in `(first, last)`. Linear in
`distance(first, last)`. -/
def flSpliceRange (pos first last : FLPos) (s x : ForwardListState α A) :
    ForwardListState α A × ForwardListState α A :=
  ({ s with elems := insertAllAt pos.index (x.elems.take last.pos |>.drop first.index) s.elems },
   { x with elems := eraseRange first.index last.pos x.elems })

/-- The moved elements are exactly those in `(first, last)`. -/
theorem flSpliceRange_elems (pos first last : FLPos) (s x : ForwardListState α A) :
    (flSpliceRange pos first last s x).2.elems = x.elems.take first.index ++ x.elems.drop last.pos := rfl

theorem flSpliceRange_length (pos first last : FLPos) (s x : ForwardListState α A)
    (hp : pos.ValidInsertPos s) :
    (flSpliceRange pos first last s x).1.elems.length = s.elems.length +
      ((x.elems.take last.pos).drop first.index).length := by
  simp only [flSpliceRange]
  rw [insertAllAt_length' _ _ _ (FLPos.validInsertPos_le pos s hp)]

theorem flSpliceRange_other (pos first last : FLPos) (s x : ForwardListState α A)
    (h1 : first.index ≤ last.pos) (h2 : last.pos ≤ x.elems.length) :
    (flSpliceRange pos first last s x).2.elems.length = x.elems.length - (last.pos - first.index) := by
  simp only [flSpliceRange]
  rw [eraseRange_length _ _ _ h1 h2]

/-- `constexpr size_type remove(const T& value)` and
`template<class Predicate> size_type remove_if(Predicate pred)`: erase all
elements equal to `value` / satisfying `pred`; return the number erased.
Throws nothing unless an exception is thrown by the comparison or predicate.
Exactly `distance(begin(), end())` applications; stable. -/
def forwardListRemoveIf (p : α → Bool) : MemberSpec PUnit (ForwardListState α A) Nat :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = { s with elems := removeIf p s.elems }
    returns := fun _ s _ r => r = s.elems.countP p
    throws := some (.onlyFrom .predicate)
    onException := none
    complexity := some (.exactly fun p => p.2.elems.length)
    invalidates := some fun _ => ⟨.erasedOnly, .erasedOnly, false⟩ }

/-- `remove` is `remove_if` with `*i == value`. -/
def forwardListRemove [BEq α] (value : α) : MemberSpec PUnit (ForwardListState α A) Nat :=
  forwardListRemoveIf (fun a => a == value)

/-- The result of `remove_if` retains a subsequence of the original elements,
in order (stability). -/
theorem forwardListRemoveIf_sublist (p : α → Bool) (s : ForwardListState α A) :
    (removeIf p s.elems).Sublist s.elems := removeIf_stable p s.elems

/-- `remove_if` makes exactly `distance(begin(), end())` applications of the
predicate. -/
theorem forwardListRemoveIf_count (p : α → Bool) (s : ForwardListState α A) :
    s.elems.length - (removeIf p s.elems).length = s.elems.countP p := by
  have := removeIf_length p s.elems
  omega

/-- `constexpr size_type unique()` and `template<class BinaryPredicate>
size_type unique(BinaryPredicate binary_pred)`: erase all but the first
element of every consecutive group of equivalent elements; return the number
erased. `binary_pred` shall be an equivalence relation. Exactly
`distance(begin(), end()) - 1` applications if non-empty, none otherwise. -/
def forwardListUnique (eq : α → α → Bool) : MemberSpec PUnit (ForwardListState α A) Nat :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = { s with elems := uniqueAdj eq s.elems }
    returns := fun _ s _ r => r = s.elems.length - (uniqueAdj eq s.elems).length
    throws := some (.onlyFrom .predicate)
    onException := none
    complexity := some (.exactly fun p => p.2.elems.length - if p.2.elems.isEmpty then 0 else 1)
    invalidates := some fun _ => ⟨.erasedOnly, .erasedOnly, false⟩ }

/-- The number of applications of the predicate: `n - 1` for a non-empty list,
zero for an empty one. -/
theorem forwardListUnique_count (eq : α → α → Bool) (l : List α) :
    uniqueAdjCount eq l = l.length - if l.isEmpty then 0 else 1 := by
  cases l with
  | nil => rfl
  | cons x t =>
    rw [uniqueAdjCount_eq eq (x :: t) (by simp)]
    simp

/-- `unique` retains a subsequence of the original elements. -/
theorem forwardListUnique_sublist (eq : α → α → Bool) (s : ForwardListState α A) :
    (uniqueAdj eq s.elems).Sublist s.elems := uniqueAdj_sublist eq s.elems

/-- If `x` is `*this` (`same = true`), merging has no effects and makes no
comparisons; otherwise `x` is empty after the merge
([forward.list.ops]/8). -/
def forwardListMerge (le : α → α → Bool) (same : Bool) (x : ForwardListState α A) :
    MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => (s.elems.Pairwise (fun a b => le a b = true) ∧
      x.elems.Pairwise (fun a b => le a b = true)) →
      s' = { s with elems := if same then s.elems else mergeSorted le s.elems x.elems }
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .comparison)
    onException := some fun _ => .noEffects
    complexity := some (.atMost fun p => if same then 0 else p.2.elems.length + x.elems.length - 1)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- The merged list has all the elements of both lists. -/
theorem forwardListMerge_length (le : α → α → Bool) (s x : ForwardListState α A) :
    (mergeSorted le s.elems x.elems).length = s.elems.length + x.elems.length :=
  mergeSorted_length le s.elems x.elems

/-- The merge makes at most `n + m - 1` comparisons. -/
theorem forwardListMerge_comparisons (le : α → α → Bool) (s x : ForwardListState α A) :
    mergeCount le s.elems x.elems ≤ s.elems.length + x.elems.length - 1 :=
  mergeCount_le le s.elems x.elems

/-- Merging a list with itself has no effects. -/
theorem forwardListMerge_self_noEffect (le : α → α → Bool) (x : ForwardListState α A)
    (s s' : ForwardListState α A) (hp : s.elems.Pairwise fun a b => le a b = true)
    (hx : x.elems.Pairwise fun a b => le a b = true)
    (h : MemberSpec.effect (forwardListMerge le true x) PUnit.unit s s') : s' = s := by
  simp only [forwardListMerge, ite_true] at h
  exact h ⟨hp, hx⟩

/-- The merge is stable: tagging the elements of `*this` and `x` by their
original position and merging the tagged sequences (breaking ties by
position) yields the same values as merging the untagged sequences
([forward.list.ops]/8, [algorithm.stable]). -/
theorem forwardListMerge_stable (le : α → α → Bool) (xs ys : List (α × Nat))
    (h : ∀ x y, x ∈ xs → y ∈ ys → x.2 ≤ y.2) :
    (List.merge xs ys (List.zipIdxLE le)).map Prod.fst =
      mergeSorted le (xs.map Prod.fst) (ys.map Prod.fst) := mergeSorted_stable le xs ys h

/-- No elements are copied by `merge`: the result is a permutation of the
concatenation. -/
theorem forwardListMerge_perm (le : α → α → Bool) (s x : ForwardListState α A) :
    (mergeSorted le s.elems x.elems).Perm (s.elems ++ x.elems) := mergeSorted_perm le s.elems x.elems

/-- `constexpr void sort()` and `template<class Compare> void sort(Compare
comp)`: stable sort according to `comp`. Approximately `N log N` comparisons.
Does not affect the validity of iterators and references. If an exception is
thrown, the order of the elements is unspecified. -/
def forwardListSort (le : α → α → Bool) : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s'.elems = sortStable le s.elems
    returns := fun _ _ _ _ => True
    throws := some (.onlyFrom .comparison)
    onException := some fun _ => .unspecified
    complexity := some (.approximatelyNLogN fun p => p.2.elems.length)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

/-- The sorted list is a permutation of the original. -/
theorem forwardListSort_perm (le : α → α → Bool) (s : ForwardListState α A) :
    (sortStable le s.elems).Perm s.elems := sortStable_perm le s.elems

/-- The sorted list is sorted. -/
theorem forwardListSort_sorted (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (s : ForwardListState α A) : (sortStable le s.elems).Pairwise (fun a b => le a b = true) :=
  sortStable_pairwise le trans total s.elems

/-- `constexpr void reverse() noexcept`: reverses the list. Linear time. Does
not affect the validity of iterators and references. -/
def forwardListReverse : MemberSpec PUnit (ForwardListState α A) Unit :=
  { pre := fun _ => True
    effect := fun _ s s' => s' = { s with elems := reverseElems s.elems }
    returns := fun _ _ _ _ => True
    throws := none
    onException := some fun _ => .noEffects
    complexity := some (.linear fun p => p.2.elems.length)
    invalidates := some fun _ => ⟨.none, .none, false⟩ }

theorem forwardListReverse_length (s : ForwardListState α A) :
    (reverseElems s.elems).length = s.elems.length := reverseElems_length s.elems

theorem forwardListReverse_perm (s : ForwardListState α A) : (reverseElems s.elems).Perm s.elems :=
  reverseElems_perm s.elems

theorem forwardListReverse_reverse (s : ForwardListState α A) :
    reverseElems (reverseElems s.elems) = s.elems := reverse_reverse s.elems

/-! ## [forward.list.erasure] Erasure -/

/-- `template<class T, class Allocator, class U = T> constexpr size_type
erase(forward_list<T, Allocator>& c, const U& value)`: equivalent to
`erase_if(c, [&](const auto& elem) { return elem == value; })`
([forward.list.erasure]/1). -/
def forwardListEraseValue [BEq α] (value : α) (s : ForwardListState α A) :
    Nat × ForwardListState α A :=
  let r := eraseIfSeq (fun a => a == value) s.elems
  (r.1, { s with elems := r.2 })

/-- `template<class T, class Allocator, class Predicate> constexpr size_type
erase_if(forward_list<T, Allocator>& c, Predicate pred)`: equivalent to
`return c.remove_if(pred)` ([forward.list.erasure]/2). -/
def forwardListEraseIf (p : α → Bool) (s : ForwardListState α A) :
    Nat × ForwardListState α A :=
  (s.elems.countP p, { s with elems := removeIf p s.elems })

/-- `erase_if` is `remove_if`: the same elements remain and the returned count
is the number of elements satisfying `pred`. -/
theorem forwardListEraseIf_eq_removeIf (p : α → Bool) (s : ForwardListState α A) :
    (forwardListEraseIf p s).2.elems = removeIf p s.elems ∧
      (forwardListEraseIf p s).1 = s.elems.countP p ∧
      ∀ r, MemberSpec.returns (forwardListRemoveIf p) PUnit.unit s
        { s with elems := removeIf p s.elems } r ↔ r = (forwardListEraseIf p s).1 := by
  simp only [forwardListEraseIf, forwardListRemoveIf]
  exact ⟨trivial, trivial, fun _ => trivial⟩

/-- `erase(c, value)` is `erase_if` with the equality predicate: the count is
the number of elements equal to `value`. -/
theorem forwardListEraseValue_eq_eraseIf [BEq α] (value : α) (s : ForwardListState α A) :
    forwardListEraseValue value s = forwardListEraseIf (fun a => a == value) s := by
  simp only [forwardListEraseValue, forwardListEraseIf]
  rw [eraseIfSeq_snd]
  have h1 := eraseIfSeq_fst (fun a => a == value) s.elems
  have h2 := removeIf_length (fun a => a == value) s.elems
  simp only [eraseIfSeq_snd] at h1
  rw [h1]
  have : s.elems.countP (fun a => a == value) = s.elems.length - (removeIf (fun a => a == value) s.elems).length := by omega
  rw [this]

#guard (forwardListEraseValue 2 (⟨[1, 2, 3, 2, 1], ()⟩ : ForwardListState Nat Unit)).1 = 2
#guard (forwardListEraseIf (fun x => x % 2 == 1) (⟨[1, 2, 3], ()⟩ : ForwardListState Nat Unit)).1 = 2
#guard flInsertAfter .beforeBegin [4, 5] (⟨[1], ()⟩ : ForwardListState Nat Unit) |>.2.elems = [4, 5, 1]
#guard (flEraseAfterRange .beforeBegin (.at 2) (⟨[1, 2, 3], ()⟩ : ForwardListState Nat Unit)).2.elems = [3]

end CppStd.Containers.Part04
