import CppStd.Containers.Part05.Common

/-!
# [list] Class template `list` — overview, constructors, capacity, modifiers

The abstract state of a `list<T, Allocator>` object is the sequence of its
element values together with its allocator. Iterators are modelled as indices
into that sequence; "iterators and references stay valid" is modelled by the
elements of the pre-state being a sub-list (same elements, same relative
order) of the post-state.
-/

namespace CppStd.Containers.Part05

open List

/-! ## [list.overview] Overview -/

/-- [list.overview]/1, /4: the abstract state of a `list<T, Allocator>`: a
sequence of elements with storage managed automatically, and its allocator. -/
structure ListC (α A : Type) where
  /-- The elements, in sequence order. -/
  elems : List α
  /-- The allocator (`get_allocator()`). -/
  alloc : A
  deriving Repr

/-- [list.overview]/4 `size_type`, implementation-defined ([container.requirements]); modelled as `Nat`. -/
def ListC.sizeType (α A : Type) : Type := SizeType

/-- `difference_type`; modelled as `Int`. -/
def ListC.diffType (α A : Type) : Type := DiffType

/-- [list.overview]/4: an iterator of a `list` is modelled as a position in
the sequence. -/
abbrev ListC.Iterator := Nat

/-- `get_allocator()`. -/
def ListC.getAllocator (l : ListC α A) : A := l.alloc

/-- [list.overview]/4 `size()`. -/
def ListC.size (l : ListC α A) : SizeType := l.elems.length

/-- [list.overview]/4 `empty()`. -/
def ListC.empty (l : ListC α A) : Bool := l.elems.isEmpty

theorem ListC.empty_iff (l : ListC α A) : l.empty = true ↔ l.size = 0 := by
  simp [ListC.empty, ListC.size]

/-- `begin()`: the position of the first element. -/
def ListC.begin (l : ListC α A) : ListC.Iterator := 0

/-- `end()`: the past-the-end position. -/
def ListC.end (l : ListC α A) : ListC.Iterator := l.size

/-- [list.overview]/4 `front()`: the first element, if any. -/
def ListC.front? (l : ListC α A) : Option α := l.elems.head?

/-- [list.overview]/4 `back()`: the last element, if any. -/
def ListC.back? (l : ListC α A) : Option α := l.elems.getLast?

/-- [list.overview]/4: `max_size()` is implementation-defined
([container.requirements]): the size of the largest possible container. -/
structure ListImpl where
  /-- `list<T, A>::max_size()`. -/
  maxSize : Nat
  deriving Repr, Inhabited

/-- `max_size()`. -/
def ListC.maxSize (I : ListImpl) (l : ListC α A) : SizeType := I.maxSize

/-- [list.overview]/2: the optional sequence container members `list` does
not provide (its iterators are only bidirectional, not random access). -/
def listNotProvided : List String := ["operator[]", "at"]

/-- [list.overview]/4: the member functions of `list` in the synopsis, with
the exception specification of each (`noexcept` condition) where the
synopsis gives one. -/
inductive ListMember where
  /-- `constexpr list() : list(Allocator()) { }` -/
  | defaultCtor
  /-- `explicit list(const Allocator&)` -/
  | ctorAllocator
  /-- `explicit list(size_type n, const Allocator& = Allocator())` -/
  | ctorN
  /-- `list(size_type n, const T& value, const Allocator& = Allocator())` -/
  | ctorNValue
  /-- `list(InputIterator first, InputIterator last, const Allocator& = Allocator())` -/
  | ctorRange
  /-- `list(from_range_t, R&& rg, const Allocator& = Allocator())` -/
  | ctorFromRange
  /-- `list(const list& x)` -/
  | copyCtor
  /-- `list(list&& x)` -/
  | moveCtor
  /-- `list(const list&, const type_identity_t<Allocator>&)` -/
  | copyCtorAlloc
  /-- `list(list&&, const type_identity_t<Allocator>&)` -/
  | moveCtorAlloc
  /-- `list(initializer_list<T>, const Allocator& = Allocator())` -/
  | ctorInitList
  /-- `~list()` -/
  | dtor
  /-- `list& operator=(const list& x)` -/
  | copyAssign
  /-- `list& operator=(list&& x) noexcept(allocator_traits<Allocator>::is_always_equal::value)` -/
  | moveAssign
  /-- `list& operator=(initializer_list<T>)` -/
  | initListAssign
  | assignRange | assignFromRange | assignN | assignInitList | getAllocator
  | begin_ | beginConst | end_ | endConst | rbegin | rbeginConst | rend | rendConst
  | cbegin | cend | crbegin | crend
  | empty_ | size_ | maxSize_ | resize | resizeValue
  | front | frontConst | back | backConst
  | emplaceFront | emplaceBack | pushFrontCopy | pushFrontMove | prependRange
  | popFront | pushBackCopy | pushBackMove | appendRange | popBack
  | emplace | insertCopy | insertMove | insertN | insertRange | insertFromRange | insertInitList
  | eraseOne | eraseRange | swap | clear
  | spliceAll | spliceOne | spliceRange | remove | removeIf | unique | uniquePred
  | merge | mergeComp | sort | sortComp | reverse
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis's `noexcept`-specifications that depend on the allocator
traits: only the move assignment (`is_always_equal`). -/
def ListMember.noexceptIf (m : ListMember) (t : AllocatorTraits) : Bool :=
  match m with
  | .moveAssign => t.noexceptIfAlwaysEqual
  | .swap => t.noexceptIfAlwaysEqual
  | _ => true

/-- [list.overview]/5: whether a type is complete is determined by
[basic.types]/[basic.defs] (not in `CppStd.Core`); supplied as a parameter. -/
structure TypeCompleteness where
  /-- The type is complete at this point of the program. -/
  complete : CppType → Prop

/-- [list.overview]/5: whether an allocator type meets the allocator
completeness requirements ([allocator.requirements.completeness]), supplied as
a parameter. -/
structure AllocCompleteness (A : Type) where
  /-- `A` meets the allocator completeness requirements. -/
  meets : Prop

/-- [list.overview]/5: an incomplete `T` may be used when instantiating
`list` if the allocator meets the allocator completeness requirements. -/
def listInstantiable (tc : TypeCompleteness) (T : CppType) (ac : AllocCompleteness A) : Prop :=
  tc.complete T ∨ ac.meets

/-- [list.overview]/5: `T` shall be complete before any member of the resulting
specialization of `list` is referenced. -/
def listMemberReferable (tc : TypeCompleteness) (T : CppType) : Prop := tc.complete T

/-- Referencing a member implies the instantiation was permitted. -/
theorem listMemberReferable_instantiable (tc : TypeCompleteness) (T : CppType)
    (ac : AllocCompleteness A) (h : listMemberReferable tc T) : listInstantiable tc T ac := Or.inl h

/-! ## [list.cons] Constructors, copy, and assignment -/

/-- [list.cons]/1 `constexpr explicit list(const Allocator& a)`: constructs
an empty `list` using the specified allocator. -/
def listCtorAllocator (α A : Type) (a : A) : ListC α A := ⟨[], a⟩

/-- [list.cons]/1–2: effects and constant complexity. -/
def listCtorAllocatorSpec (α A : Type) : CtorSpec A (ListC α A) where
  pre := fun _ => True
  result := fun a s => s = listCtorAllocator α A a
  exspec := .none
  complexity := .constant
  cost := fun _ => Cost.zero

theorem listCtorAllocator_size (α A : Type) (a : A) : (listCtorAllocator α A a).size = 0 := rfl

/-- `list()` is `list(Allocator())`: constructs an empty list with a
default-constructed allocator. -/
def listDefaultCtor (α A : Type) [Inhabited A] : ListC α A := listCtorAllocator α A default

/-- [list.cons]/3 `constexpr explicit list(size_type n, const Allocator&)`:
`n` default-inserted elements. -/
def listCtorN (α A : Type) [DefaultInsertable α] (n : Nat) (a : A) : ListC α A :=
  ⟨List.replicate n DefaultInsertable.default, a⟩

/-- [list.cons]/3: `T` is Cpp17DefaultInsertable; `n` default-inserted
elements; linear in `n` (one default construction per element). -/
def listCtorNSpec (α A : Type) [DefaultInsertable α] : CtorSpec (Nat × A) (ListC α A) where
  pre := fun _ => True
  result := fun (n, a) s => s = listCtorN α A n a
  exspec := .only [.defaultCtor]
  complexity := .linear .inserted
  cost := fun (n, _) => { ctors := n }

theorem listCtorN_size (α A : Type) [DefaultInsertable α] (n : Nat) (a : A) :
    (listCtorN α A n a).size = n := List.length_replicate

theorem listCtorN_get (α A : Type) [DefaultInsertable α] (n i : Nat) (a : A) (h : i < n) :
    (listCtorN α A n a).elems[i]? = some DefaultInsertable.default := by
  simp [listCtorN, h]

/-- [list.cons]/4 `list(size_type n, const T& value, const Allocator&)`:
`n` copies of `value`. -/
def listCtorNValue (α A : Type) [CopyInsertable α] (n : Nat) (value : α) (a : A) : ListC α A :=
  ⟨List.replicate n (CopyInsertable.copy value), a⟩

/-- [list.cons]/4: `T` is Cpp17CopyInsertable; `n` copies of `value`; linear
in `n` (exactly `n` copy constructions). -/
def listCtorNValueSpec (α A : Type) [CopyInsertable α] : CtorSpec (Nat × α × A) (ListC α A) where
  pre := fun _ => True
  result := fun (n, value, a) s => s = listCtorNValue α A n value a
  exspec := .only [.copyCtor]
  complexity := .linear .inserted
  cost := fun (n, _, _) => { ctors := n }

theorem listCtorNValue_size (α A : Type) [CopyInsertable α] (n : Nat) (v : α) (a : A) :
    (listCtorNValue α A n v a).size = n := List.length_replicate

theorem listCtorNValue_get (α A : Type) [CopyInsertable α] {n i : Nat} (v : α) (a : A) (h : i < n) :
    (listCtorNValue α A n v a).elems[i]? = some (CopyInsertable.copy v) := by
  simp [listCtorNValue, h]

/-- [list.cons]/5 `list(InputIterator first, InputIterator last, const Allocator&)`:
constructs a list equal to the range `[first, last)` (and /6, the
`from_range_t` overload: the elements of `rg`). -/
def listCtorRange (α A : Type) (r : Range α) (a : A) : ListC α A := ⟨r, a⟩

/-- [list.cons]/5–6: the list equals the range; linear in
`distance(first, last)` / `ranges::distance(rg)`. -/
def listCtorRangeSpec (α A : Type) : CtorSpec (Range α × A) (ListC α A) where
  pre := fun _ => True
  result := fun (r, a) s => s = listCtorRange α A r a
  exspec := .only Exception.elementInit
  complexity := .linear .distance
  cost := fun (r, _) => { ctors := r.length }

/-- [list.cons]/5: "constructs a `list` equal to the range": the constructed
list is the range, element for element. -/
theorem listCtorRange_eq (α : Type) (r : Range α) (a : A) : (listCtorRange α A r a).elems = r := rfl

theorem listCtorRange_size (α : Type) (r : Range α) (a : A) :
    (listCtorRange α A r a).size = Range.distance r := rfl

/-- The deduction guides `list(InputIterator, InputIterator, Allocator = Allocator())
-> list<iter-value-t<InputIterator>, Allocator>` and the `from_range_t`
guide: the element type of the list is the range's value type. -/
def listDeducedElemType (α : Type) (r : Range α) : Type := α

/-! ## [list.capacity] Capacity -/

/-- [list.capacity]/1 `resize(sz)`: if `size() < sz`, appends `sz - size()`
default-inserted elements; otherwise erases the tail so that the size is
`sz` (`erase(begin() + sz, end())`). -/
def listResize (α A : Type) [DefaultInsertable α] (sz : Nat) (l : ListC α A) : ListC α A :=
  if l.elems.length < sz then ⟨l.elems ++ List.replicate (sz - l.elems.length) DefaultInsertable.default, l.alloc⟩
  else ⟨l.elems.take sz, l.alloc⟩

/-- [list.capacity]/1: `T` is Cpp17DefaultInsertable; effects as above. -/
def listResizeSpec (α A : Type) [DefaultInsertable α] : MemberSpec (ListC α A) Nat Unit where
  pre := fun _ _ => True
  effects l sz l' := l' = listResize α A sz l
  returns := fun _ _ _ r => r = ()
  exspec := .only [.defaultCtor]
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun l sz => { ctors := sz - l.elems.length, dtors := l.size - sz }

theorem listResize_take [DefaultInsertable α] (sz : Nat) (l : ListC α A) (h : sz ≤ l.size) :
    (listResize α A sz l).elems = l.elems.take sz := by
  simp only [listResize, ListC.size] at h ⊢
  split
  · next h' => exact absurd h' (Nat.not_lt.2 h)
  · rfl

/-- Resizing yields a list of size exactly `sz`. -/
theorem listResize_size [DefaultInsertable α] (sz : Nat) (l : ListC α A) :
    (listResize α A sz l).size = sz := by
  simp only [listResize, ListC.size]
  split
  · next h =>
    rw [List.length_append, List.length_replicate, Nat.add_comm]
    exact Nat.sub_add_cancel (Nat.le_of_lt h)
  · next h => rw [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt h)]

/-- [list.capacity]/2 `resize(sz, c)`: as if by
`if (sz > size()) insert(end(), sz - size(), c); else if (sz < size()) erase(begin() + sz, end())`. -/
def listResizeValue (α A : Type) [CopyInsertable α] (sz : Nat) (c : α) (l : ListC α A) : ListC α A :=
  if l.elems.length < sz then ⟨l.elems ++ List.replicate (sz - l.elems.length) (CopyInsertable.copy c), l.alloc⟩
  else ⟨l.elems.take sz, l.alloc⟩

/-- [list.capacity]/2: `T` is Cpp17CopyInsertable; effects as above. -/
def listResizeValueSpec (α A : Type) [CopyInsertable α] : MemberSpec (ListC α A) (Nat × α) Unit where
  pre := fun _ _ => True
  effects := fun l (sz, c) l' => l' = listResizeValue α A sz c l
  returns := fun _ _ _ r => r = ()
  exspec := .only [.copyCtor]
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun l (sz, _) => { ctors := sz - l.elems.length, dtors := l.elems.length - sz }

/-- Resizing with copies yields a list of size exactly `sz`. -/
theorem listResizeValue_size [CopyInsertable α] (sz : Nat) (c : α) (l : ListC α A) :
    (listResizeValue α A sz c l).size = sz := by
  simp only [listResizeValue, ListC.size]
  split
  · next h =>
    rw [List.length_append, List.length_replicate, Nat.add_comm]
    exact Nat.sub_add_cancel (Nat.le_of_lt h)
  · next h => rw [List.length_take, Nat.min_eq_left (Nat.le_of_not_lt h)]

/-- `resize(sz, c)` is equivalent to the code in [list.capacity]/2: inserting
copies at the end when growing, erasing the tail when shrinking, doing
nothing when the size is already `sz`. -/
theorem listResizeValue_eq_code [CopyInsertable α] (sz : Nat) (c : α) (l : ListC α A) :
    (listResizeValue α A sz c l).elems =
      if sz > l.elems.length then l.elems ++ List.replicate (sz - l.elems.length) (CopyInsertable.copy c)
      else if sz < l.elems.length then l.elems.take sz else l.elems := by
  simp only [listResizeValue]
  split
  · next h => simp [h]
  · next h =>
    rw [Nat.not_lt] at h
    by_cases h' : sz < l.elems.length
    · simp [h']
    · rw [Nat.not_lt] at h'
      rw [if_neg (Nat.not_lt.2 h')]
      exact List.take_of_length_le h'

/-! ## [list.modifiers] Modifiers -/

/-- Insert the elements `xs` before position `p` ([list.modifiers]/1). -/
def listInsertAt : Nat → List α → List α → List α
  | 0, xs, l => xs ++ l
  | p + 1, xs, [] => xs
  | p + 1, xs, y :: l => y :: listInsertAt p xs l

/-- `insert(position, x)` (copy or move): one element before `position`. -/
def listInsertOne (p : Nat) (x : α) (l : List α) : List α := listInsertAt p [x] l

/-- `insert(position, n, x)`. -/
def listInsertN (p n : Nat) (x : α) (l : List α) : List α := listInsertAt p (List.replicate n x) l

/-- `insert(position, first, last)` / `insert(position, il)` /
`insert_range(position, rg)`. -/
def listInsertRange (p : Nat) (xs : List α) (l : List α) : List α := listInsertAt p xs l

/-- `emplace_front(args...)`, `push_front(x)`: one element at the front. -/
def listPushFront (x : α) (l : List α) : List α := x :: l

/-- `emplace_back(args...)`, `push_back(x)`: one element at the back. -/
def listPushBack (x : α) (l : List α) : List α := l ++ [x]

/-- `prepend_range(rg)`. -/
def listPrependRange (xs : List α) (l : List α) : List α := xs ++ l

/-- `append_range(rg)`. -/
def listAppendRange (xs : List α) (l : List α) : List α := l ++ xs

theorem listInsertAt_length : ∀ (p : Nat) (xs : List α) (l : List α),
    (listInsertAt p xs l).length = l.length + xs.length := by
  intro p xs l
  induction p generalizing l with
  | zero => simp [listInsertAt, Nat.add_comm]
  | succ p ih =>
    cases l with
    | nil => simp [listInsertAt, ih]
    | cons y l => simp [listInsertAt, ih, Nat.add_assoc, Nat.add_comm]

theorem listInsertOne_length (p : Nat) (x : α) (l : List α) :
    (listInsertOne p x l).length = l.length + 1 := by
  rw [listInsertOne, listInsertAt_length]; rfl

/-- [list.modifiers]/2: insertion does not affect the validity of iterators
and references: every element of the list before the insertion is still an
element afterwards, in the same relative order. -/
theorem listInsertAt_sublist : ∀ (p : Nat) (xs : List α) (l : List α), l <+ listInsertAt p xs l := by
  intro p xs l
  induction p generalizing l with
  | zero => simp [listInsertAt]
  | succ p ih =>
    cases l with
    | nil => simp [listInsertAt]
    | cons y l => simp only [listInsertAt]; exact Sublist.cons₂ _ (ih l)

/-- Elements before the insertion point keep their values. -/
theorem listInsertAt_take : ∀ (p : Nat) (xs : List α) (l : List α), p ≤ l.length →
    (listInsertAt p xs l).take p = l.take p := by
  intro p xs l
  induction p generalizing l with
  | zero => intro _; simp [listInsertAt]
  | succ p ih =>
    cases l with
    | nil => intro h; simp at h
    | cons y l => intro h; simp only [listInsertAt]; exact congrArg (List.cons y) (ih l (Nat.le_of_succ_le_succ h))

/-- Elements after the insertion point keep their values: the elements after
the inserted block are the old tail. -/
theorem listInsertAt_drop : ∀ (p : Nat) (xs : List α) (l : List α), p ≤ l.length →
    (listInsertAt p xs l).drop p = xs ++ l.drop p := by
  intro p xs l
  induction p generalizing l with
  | zero => intro _; simp [listInsertAt]
  | succ p ih =>
    cases l with
    | nil => intro h; simp at h
    | cons y l => intro h; simp [listInsertAt, ih l (Nat.le_of_succ_le_succ (by simpa using h))]

/-- Inserting at `position == size()` appends: `insert(end(), xs)`. -/
theorem listInsertAt_end (p : Nat) (xs : List α) (l : List α) (h : p = l.length) :
    listInsertAt p xs l = l ++ xs := by
  subst h
  induction l with
  | nil => simp [listInsertAt]
  | cons y l ih => simp [listInsertAt, ih]

/-- Inserting at `begin()` prepends: `insert(begin(), xs)`. -/
theorem listInsertAt_begin (xs : List α) (l : List α) : listInsertAt 0 xs l = xs ++ l := rfl

/-- [list.modifiers]/1: the arguments of the insertion functions. -/
structure ListInsertArgs (α : Type) where
  /-- `position`. -/
  position : Nat
  /-- The elements inserted. -/
  inserted : List α
  /-- Whether each element is constructed by a copy (`false`) or a move
  (`true`) of the argument. -/
  moved : Bool
  deriving Repr

/-- [list.modifiers]/1–2: the common specification of `insert`, `emplace`,
`push_front`, `push_back`, `prepend_range`, `append_range`: the elements are
inserted at `position`; constant time and one construction for a single
element, linear in the number of elements with one construction each for
several; iterators and references remain valid; no effects if an exception
is thrown. -/
def listInsertSpec (α A : Type) : MemberSpec (ListC α A) (ListInsertArgs α) Unit where
  pre := fun _ _ => True
  effects := fun l a l' => l' = ⟨listInsertAt a.position a.inserted l.elems, l.alloc⟩
  returns := fun _ _ _ r => r = ()
  exspec := .only Exception.elementInit
  onException := fun _ => .noEffects
  complexity := .linear .inserted
  cost := fun _ a => { ctors := a.inserted.length }

/-- The insertion leaves the old elements valid: the pre-state's elements are
a sub-list of the post-state's. -/
theorem listInsertSpec_valid (l : ListC α A) (a : ListInsertArgs α) (l' : ListC α A)
    (h : (listInsertSpec α A).effects l a l') : l.elems <+ l'.elems := by
  simp only [listInsertSpec, MemberSpec.effects] at h
  subst h
  exact listInsertAt_sublist _ _ _

/-- Single-element insertion costs exactly one constructor call; inserting
`n` elements costs exactly `n`. -/
theorem listInsertSpec_cost_single (l : ListC α A) (a : ListInsertArgs α) (h : a.inserted.length = 1) :
    ((listInsertSpec α A).cost l a).ctors = 1 := by simp [listInsertSpec, h]

theorem listInsertSpec_cost (l : ListC α A) (a : ListInsertArgs α) :
    ((listInsertSpec α A).cost l a).ctors = a.inserted.length := rfl

/-- [list.modifiers]/1: `emplace`/`emplace_front`/`emplace_back` return a
reference (or iterator) to the new element. -/
def listEmplaceSpec (α A : Type) : MemberSpec (ListC α A) (Nat × α) (ListC.Iterator × α) where
  pre := fun _ _ => True
  effects := fun l (p, x) l' => l' = ⟨listInsertOne p x l.elems, l.alloc⟩
  returns := fun _ (p, x) l' r => r = (p, x) ∧ l'.elems[p]? = some x
  exspec := .only Exception.elementInit
  onException := fun _ => .noEffects
  complexity := .constant
  cost := fun _ _ => { ctors := 1 }

/-- The reference returned by `emplace` refers to the inserted element. -/
theorem listEmplace_get : ∀ (p : Nat) (x : α) (l : List α), p ≤ l.length →
    (listInsertOne p x l)[p]? = some x := by
  intro p x l
  induction p generalizing l with
  | zero => intro _; simp [listInsertOne, listInsertAt]
  | succ p ih =>
    cases l with
    | nil => intro h; simp at h
    | cons y l =>
      intro h
      simp only [listInsertOne, listInsertAt, List.getElem?_cons_succ]
      show (listInsertOne p x l)[p]? = some x
      exact ih l (Nat.le_of_succ_le_succ h)

/-- Erase the elements at positions `[first, last)` ([list.modifiers]/3). -/
def listEraseRange : Nat → Nat → List α → List α
  | 0, last, l => l.drop last
  | first + 1, 0, l => l.take (first + 1) ++ l
  | first + 1, last + 1, [] => []
  | first + 1, last + 1, y :: l => y :: listEraseRange first last l

/-- `erase(position)`. -/
def listEraseOne (p : Nat) (l : List α) : List α := listEraseRange p (p + 1) l

/-- `pop_front()`. -/
def listPopFront (l : List α) : List α := listEraseRange 0 1 l

/-- `pop_back()`. -/
def listPopBack (l : List α) : List α := listEraseRange (l.length - 1) l.length l

/-- `clear()`. -/
def listClear (α A : Type) (l : ListC α A) : ListC α A := ⟨[], l.alloc⟩

theorem listEraseRange_length : ∀ (first last : Nat) (l : List α), first ≤ last → last ≤ l.length →
    (listEraseRange first last l).length = l.length - (last - first) := by
  intro first
  induction first with
  | zero => intro last l h₁ h₂; simp only [listEraseRange, List.length_drop]; omega
  | succ first ih =>
    intro last l h₁ h₂
    cases l with
    | nil =>
      cases last with
      | zero => simp [listEraseRange]
      | succ last => simp at h₂
    | cons y l =>
      cases last with
      | zero => simp at h₁
      | succ last =>
        have hlen : last ≤ l.length := Nat.le_of_succ_le_succ (by simpa using h₂)
        have hx : last + 1 - (first + 1) = last - first := by omega
        simp only [listEraseRange, List.length_cons]
        rw [ih last l (by simpa using h₁) hlen, hx]
        omega

/-- [list.modifiers]/3: erasing invalidates only the iterators and references
to the erased elements: the remaining elements are a sub-list of the old ones. -/
theorem listEraseRange_sublist : ∀ (first last : Nat) (l : List α), first ≤ last → last ≤ l.length →
    listEraseRange first last l <+ l := by
  intro first
  induction first with
  | zero => intro last l _ _; exact List.drop_sublist last l
  | succ first ih =>
    intro last l h₁ h₂
    cases l with
    | nil => cases last <;> simp [listEraseRange]
    | cons y l =>
      cases last with
      | zero => simp at h₁
      | succ last =>
        have hlen : last ≤ l.length := Nat.le_of_succ_le_succ (by simpa using h₂)
        rw [listEraseRange]
        exact Sublist.cons_cons y (ih last l (by simpa using h₁) hlen)

/-- [list.modifiers]/3: the iterator returned by `erase(first, last)` refers
to the element that was at `last` (or is the end iterator). -/
theorem listEraseRange_get : ∀ (first last : Nat) (l : List α), first ≤ last → last ≤ l.length →
    (listEraseRange first last l)[first]? = l[last]? := by
  intro first
  induction first with
  | zero => intro last l _ _; simp only [listEraseRange, List.getElem?_drop, Nat.zero_add, Nat.add_zero]
  | succ first ih =>
    intro last l h₁ h₂
    cases l with
    | nil =>
      cases last <;> simp [listEraseRange] at *
    | cons y l =>
      cases last with
      | zero => simp at h₁
      | succ last =>
        have hlen : last ≤ l.length := Nat.le_of_succ_le_succ (by simpa using h₂)
        simp only [listEraseRange, List.getElem?_cons_succ]
        exact ih last l (by simpa using h₁) hlen

/-- [list.modifiers]/3–5: `erase(position)`, `erase(first, last)`, `pop_front`,
`pop_back`, `clear()`: only the erased elements are invalidated; throws
nothing; erasing a single element calls the destructor once in constant time,
erasing a range is linear in the size of the range with one destructor call
per erased element. -/
def listEraseSpec (α A : Type) : MemberSpec (ListC α A) (Nat × Nat) ListC.Iterator where
  pre := fun l (f, t) => f ≤ t ∧ t ≤ l.size
  effects := fun l (f, t) l' => l' = ⟨listEraseRange f t l.elems, l.alloc⟩
  returns := fun l (f, t) l' r => r = f ∧ l'.elems[f]? = l.elems[t]?
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distance
  cost := fun l (f, t) => { dtors := t - f }

/-- Erasing a range `[f, t)` calls the destructor exactly `t - f` times, which
is the number of elements erased ([list.modifiers]/3). -/
theorem listEraseSpec_cost (l : ListC α A) (f t : Nat) (h₁ : f ≤ t) (h₂ : t ≤ l.size) :
    ((listEraseSpec α A).cost l (f, t)).dtors = l.size - (listEraseRange f t l.elems).length := by
  rw [listEraseRange_length f t l.elems h₁ h₂, ListC.size]
  exact (Nat.sub_sub_self (Nat.le_trans (Nat.sub_le t f) h₂)).symm

/-- Erasing a single element is a constant-time operation with exactly one
call to the destructor. -/
theorem listEraseSpec_cost_single (l : ListC α A) (p : Nat) :
    ((listEraseSpec α A).cost l (p, p + 1)).dtors = 1 := by
  simp [listEraseSpec]

/-- The erasing leaves the non-erased elements valid: the post-state's
elements are a sub-list of the pre-state's. -/
theorem listEraseSpec_valid (l : ListC α A) (f t : Nat) (l' : ListC α A)
    (h : (listEraseSpec α A).effects l (f, t) l') (h₁ : f ≤ t) (h₂ : t ≤ l.size) :
    l'.elems <+ l.elems := by
  simp only [listEraseSpec, MemberSpec.effects] at h
  subst h
  exact listEraseRange_sublist f t _ h₁ h₂

theorem listEraseSpec_deterministic (l : ListC α A) (f t : Nat) (s₁ s₂ : ListC α A)
    (r₁ r₂ : ListC.Iterator) (h₁ : (listEraseSpec α A).effects l (f, t) s₁)
    (h₂ : (listEraseSpec α A).effects l (f, t) s₂)
    (hr₁ : (listEraseSpec α A).returns l (f, t) s₁ r₁)
    (hr₂ : (listEraseSpec α A).returns l (f, t) s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [listEraseSpec, MemberSpec.effects, MemberSpec.returns] at h₁ h₂ hr₁ hr₂
  exact ⟨h₁.trans h₂.symm, hr₁.1.trans hr₂.1.symm⟩

/-- `pop_front()` on a non-empty list removes the first element. -/
theorem listPopFront_cons (x : α) (l : List α) : listPopFront (x :: l) = l := by
  simp [listPopFront, listEraseRange]

/-- `pop_back()` on a non-empty list removes the last element. -/
theorem listPopBack_cons : ∀ (x : α) (l : List α), listPopBack (x :: l) = (x :: l).dropLast := by
  intro x l
  induction l generalizing x with
  | nil => simp [listPopBack, listEraseRange]
  | cons y ys ih =>
    simp only [listPopBack, List.length_cons, Nat.add_sub_cancel, listEraseRange, List.dropLast_cons_cons]
    have h : listEraseRange ys.length (ys.length + 1) (y :: ys) = listPopBack (y :: ys) := by
      simp only [listPopBack, List.length_cons, Nat.add_sub_cancel]
    rw [h, ih y]

/-- `clear()` leaves an empty list with the same allocator. -/
theorem listClear_size (l : ListC α A) : (listClear α A l).size = 0 := rfl

theorem listClear_alloc (l : ListC α A) : (listClear α A l).getAllocator = l.getAllocator := rfl

/-- [list.modifiers]/4: `swap(list&)`: exchanges the contents (and, per
[container.requirements], the allocators); `noexcept` if `is_always_equal`. -/
def listSwap (l₁ l₂ : ListC α A) : ListC α A × ListC α A :=
  (⟨l₂.elems, l₂.alloc⟩, ⟨l₁.elems, l₁.alloc⟩)

theorem listSwap_involution (l₁ l₂ : ListC α A) :
    listSwap (listSwap l₁ l₂).1 (listSwap l₁ l₂).2 = (l₁, l₂) := by
  simp [listSwap]

/-- [list.cons]/9: `list& operator=(const list& x)`: copies the elements; throws what the
copy assignment of `T` throws. -/
def ListC.copyAssign (v : ListC α A) (x : ListC α A) : ListC α A :=
  ⟨x.elems, v.alloc⟩

/-- [list.cons]/10: `list& operator=(list&& x)`: takes the elements of `x`, which is left
empty; `noexcept(allocator_traits<Allocator>::is_always_equal::value)`. -/
def ListC.moveAssign (v : ListC α A) (x : ListC α A) : ListC α A × ListC α A :=
  (⟨x.elems, v.alloc⟩, ⟨[], x.alloc⟩)

/-- [list.cons]/11: `list& operator=(initializer_list<T>)`: assigns the list's elements. -/
def ListC.initListAssign (v : ListC α A) (il : List α) : ListC α A :=
  ⟨il, v.alloc⟩

/-- [list.cons]/9. -/
def ListC.copyAssignSpec : MemberSpec (ListC α A × ListC α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s'.1 = s.1.copyAssign s.2 ∧ s'.2 = s.2
  returns := fun _ _ _ r => r = ()
  exspec := .only [.assign, .copyCtor]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [list.cons]/10. -/
def ListC.moveAssignSpec : MemberSpec (ListC α A × ListC α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s'.1 = (s.1.moveAssign s.2).1 ∧ s'.2 = (s.1.moveAssign s.2).2
  returns := fun _ _ _ r => r = ()
  exspec := .only [.moveAssign]
  onException := fun _ => .unspecified
  complexity := .constant

/-- [list.cons]/11. -/
def ListC.initListAssignSpec : MemberSpec (ListC α A) (List α) Unit where
  pre := fun _ _ => True
  effects v il s' := s' = v.initListAssign il
  returns := fun _ _ _ r => r = ()
  exspec := .only [.assign, .copyCtor]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [list.cons]/10: the move assignment leaves the source empty and is `noexcept`
iff `is_always_equal`. -/
theorem ListC.moveAssign_src_empty (v x : ListC α A) : (v.moveAssign x).2.size = 0 := rfl

theorem ListC.moveAssign_noexcept (t : AllocatorTraits) :
    (ListMember.moveAssign.noexceptIf t) = t.noexceptIfAlwaysEqual := rfl


end CppStd.Containers.Part05
