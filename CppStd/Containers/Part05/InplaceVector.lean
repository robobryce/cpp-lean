import CppStd.Containers.Part05.Common
import CppStd.Containers.Part05.ListOps

/-!
# [inplace_vector] Class template `inplace_vector` — fixed-capacity vector

The abstract state of an `inplace_vector<T, N, Allocator>` is the sequence of
its elements (at most `N`) and its allocator. The elements are stored inside
the object itself, so no operation ever reallocates: iterators to elements
are never invalidated by insertion or deletion. A "try" operation returns a
null pointer (modelled by `none`) instead of throwing when the vector is full.
-/

namespace CppStd.Containers.Part05

open List

/-! ## [inplace_vector.overview] Overview -/

/-- [inplace_vector.overview]/1: the abstract state of `inplace_vector<T, N, Allocator>`:
at most `N` elements stored in place, and the allocator. -/
structure InplaceVector (α A : Type) where
  /-- The elements, in sequence order. -/
  elems : List α
  /-- The allocator (`get_allocator()`). -/
  alloc : A
  deriving Repr

/-- [inplace_vector.overview]/1: `size() ≤ N`: the fixed capacity. -/
def InplaceVector.Invariant (N : Nat) (v : InplaceVector α A) : Prop := v.elems.length ≤ N

/-- [inplace_vector.overview]/1 `size_type`; modelled as `Nat`. -/
def InplaceVector.sizeType (α A : Type) : Type := SizeType

/-- [inplace_vector.overview]/1: an iterator is modelled as an index into the
element sequence. -/
abbrev InplaceVector.Iterator := Nat

/-- [inplace_vector.overview]/2 `size()`. -/
def InplaceVector.size (v : InplaceVector α A) : SizeType := v.elems.length

/-- [inplace_vector.overview]/1: an iterator is valid when its index is at most `size()`. -/
def InplaceVector.Valid (v : InplaceVector α A) (it : InplaceVector.Iterator) : Prop :=
  it ≤ v.size

/-- [inplace_vector.overview]/1: `get_allocator()`. -/
def InplaceVector.getAllocator (v : InplaceVector α A) : A := v.alloc

/-- [inplace_vector.overview]/2 `empty()`. -/
def InplaceVector.empty (v : InplaceVector α A) : Bool := v.elems.isEmpty

theorem InplaceVector.empty_iff (v : InplaceVector α A) : v.empty = true ↔ v.size = 0 := by
  simp [InplaceVector.empty, InplaceVector.size]

/-- [inplace_vector.capacity]/1 `capacity()`: always `N`. -/
def InplaceVector.capacity (N : Nat) (v : InplaceVector α A) : SizeType := N

/-- [inplace_vector.capacity]/2 `max_size()`: `N`. -/
def InplaceVector.maxSize (N : Nat) (v : InplaceVector α A) : SizeType := N

/-- [inplace_vector.capacity]/3 `full()`: `size() == capacity()`. -/
def InplaceVector.full (N : Nat) (v : InplaceVector α A) : Bool := v.size == N

/-- [inplace_vector.capacity]/3: a vector of maximal size is full. -/
theorem InplaceVector.full_of_len (N : Nat) (v : InplaceVector α A) (h : v.elems.length = N) :
    v.full N = true := by simp [InplaceVector.full, InplaceVector.size, h]

/-- [inplace_vector.overview]/1: `begin()` / `end()`. -/
def InplaceVector.begin (v : InplaceVector α A) : InplaceVector.Iterator := 0

def InplaceVector.end (v : InplaceVector α A) : InplaceVector.Iterator := v.size

/-- [inplace_vector.overview]/2: iterators never move: the elements of the pre-state are a
prefix of the elements of every later state produced by the modifiers below.
[InplaceVector.overview]/1: for `N == 0` the vector has no elements, so every value
with the invariant is the empty vector (the type is trivial as far as its state goes). -/
theorem InplaceVector.invariant_zero (v : InplaceVector α A) (h : v.Invariant 0) :
    v.elems = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)

/-- [inplace_vector.overview]/1: two `inplace_vector<T, 0, A>` values with the same allocator
have the same state. -/
theorem InplaceVector.ext_zero {v w : InplaceVector α A} (hv : v.Invariant 0) (hw : w.Invariant 0)
    (ha : v.alloc = w.alloc) : v = w := by
  have h1 := v.invariant_zero hv
  have h2 := w.invariant_zero hw
  rw [InplaceVector.mk.injEq]
  exact ⟨by rw [h1, h2], ha⟩

/-! ## [inplace_vector.cons] Constructors -/

/-- [inplace_vector.cons]/1: `explicit inplace_vector(const Allocator& alloc = Allocator())`:
an empty vector. -/
def inplaceDefault (a : A) : InplaceVector α A := ⟨[], a⟩

/-- [inplace_vector.cons]/1. -/
theorem inplaceDefault_size (a : A) : (inplaceDefault (α := α) a).size = 0 := rfl

/-- [inplace_vector.cons]/2: `explicit inplace_vector(size_type n)` and
/3 `inplace_vector(size_type n, const T& value)`: `n` elements; throws
`bad_alloc` if `n > N`. -/
def inplaceOfCount (a : A) (n : Nat) (x : α) : InplaceVector α A :=
  ⟨List.replicate n x, a⟩

/-- [inplace_vector.cons]/2–3. -/
theorem inplaceOfCount_size (a : A) (n : Nat) (x : α) : (inplaceOfCount (α := α) a n x).size = n :=
  List.length_replicate

/-- [inplace_vector.cons]/4: `inplace_vector(from_range_t, R&& rg, const Allocator& alloc = Allocator())`
(and the iterator-pair form): the elements of the range; throws `bad_alloc` if
`distance(rg) > N`. -/
def inplaceOfRange (a : A) (rg : Range α) : InplaceVector α A := ⟨rg, a⟩

/-- [inplace_vector.cons]/4. -/
theorem inplaceOfRange_size (a : A) (rg : Range α) : (inplaceOfRange (α := α) a rg).size = rg.length := rfl

/-- [inplace_vector.cons]/5: the copy constructor. -/
def inplaceCopy (v : InplaceVector α A) : InplaceVector α A := ⟨v.elems, v.alloc⟩

/-- [inplace_vector.cons]/6: the move constructor: `noexcept`; the moved-from vector is empty. -/
def inplaceMove (v : InplaceVector α A) : InplaceVector α A × InplaceVector α A :=
  (⟨v.elems, v.alloc⟩, ⟨[], v.alloc⟩)

/-- [inplace_vector.cons]/6. -/
theorem inplaceMove_movedFrom_empty (v : InplaceVector α A) : (inplaceMove v).2.size = 0 := rfl

/-- [inplace_vector.cons]/7: `inplace_vector(initializer_list<T>, const Allocator& alloc = Allocator())`. -/
def inplaceOfInitList (a : A) (il : List α) : InplaceVector α A := inplaceOfRange a il

/-- [inplace_vector.cons]/1: the default constructor: constant; throws what the allocator
constructor throws. -/
def inplaceDefaultSpec : CtorSpec A (InplaceVector α A) where
  pre := fun _ => True
  result a v := v = inplaceDefault a
  exspec := .only [.other]
  complexity := .constant

/-- [inplace_vector.cons]/2: `inplace_vector(n)`: `n` default insertions; throws
`bad_alloc` if `n > N`. -/
def inplaceOfCountSpec [DefaultInsertable α] (N : Nat) : CtorSpec (A × Nat) (InplaceVector α A) where
  pre p := p.2 ≤ N
  result p v := v = inplaceOfCount p.1 p.2 (DefaultInsertable.default : α)
  exspec := .only [.badAlloc, .defaultCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2 }

/-- [inplace_vector.cons]/3: `inplace_vector(n, value)`: `n` copy constructions. -/
def inplaceOfCountValueSpec [CopyInsertable α] (N : Nat) :
    CtorSpec (A × Nat × α) (InplaceVector α A) where
  pre p := p.2.1 ≤ N
  result p v := v = inplaceOfCount p.1 p.2.1 (CopyInsertable.copy p.2.2)
  exspec := .only [.badAlloc, .copyCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2.1 }

/-- [inplace_vector.cons]/4: the range constructor: throws `bad_alloc` if the range is too long. -/
def inplaceOfRangeSpec (N : Nat) : CtorSpec (A × Range α) (InplaceVector α A) where
  pre p := p.2.length ≤ N
  result p v := v = inplaceOfRange p.1 p.2
  exspec := .only [.badAlloc, .copyCtor, .moveCtor, .iteratorOp]
  complexity := .linear .distance
  cost := fun p => { Cost.zero with ctors := p.2.length }

/-- [inplace_vector.cons]/5: the copy constructor: linear in `size()`. -/
def inplaceCopySpec : CtorSpec (InplaceVector α A) (InplaceVector α A) where
  pre := fun _ => True
  result v v' := v' = inplaceCopy v
  exspec := .only [.copyCtor]
  complexity := .linear .size
  cost := fun v => { Cost.zero with ctors := v.size }

/-- [inplace_vector.cons]/6: the move constructor: `noexcept`, constant. -/
def inplaceMoveSpec : CtorSpec (InplaceVector α A) (InplaceVector α A × InplaceVector α A) where
  pre := fun _ => True
  result v v' := v' = inplaceMove v
  exspec := .none
  complexity := .constant

/-- [inplace_vector.cons]/7: `operator=(const inplace_vector& x)`: copies the elements. -/
def InplaceVector.copyAssign (v : InplaceVector α A) (x : InplaceVector α A) : InplaceVector α A :=
  inplaceCopy x

/-- [inplace_vector.cons]/8: `operator=(inplace_vector&& x)`: `noexcept`; takes the
elements of `x`, leaving `x` empty. -/
def InplaceVector.moveAssign (v : InplaceVector α A) (x : InplaceVector α A) :
    InplaceVector α A × InplaceVector α A :=
  inplaceMove x

/-- [inplace_vector.cons]/9: `operator=(initializer_list<T>)`: assigns the list. -/
def InplaceVector.initListAssign (v : InplaceVector α A) (il : List α) : InplaceVector α A :=
  ⟨il, v.alloc⟩

/-- [inplace_vector.cons]/7: copy assignment: linear in `x.size()`; throws what the copy
assignment of `T` throws. -/
def InplaceVector.copyAssignSpec : MemberSpec (InplaceVector α A) (InplaceVector α A) Unit where
  pre := fun _ _ => True
  effects v x s' := s' = v.copyAssign x
  returns := fun _ _ _ r => r = ()
  exspec := .only [.assign, .copyCtor]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-- [inplace_vector.cons]/8: move assignment: `noexcept`, constant. -/
def InplaceVector.moveAssignSpec : MemberSpec (InplaceVector α A) (InplaceVector α A) Unit where
  pre := fun _ _ => True
  effects v x s' := (v.moveAssign x).1 = s'
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.cons]/9. -/
def InplaceVector.initListAssignSpec (N : Nat) : MemberSpec (InplaceVector α A) (List α) Unit where
  pre v il := il.length ≤ N
  effects v il s' := s' = v.initListAssign il
  returns := fun _ _ _ r => r = ()
  exspec := .only [.badAlloc, .assign, .copyCtor]
  onException := fun _ => .unspecified
  complexity := .linear .size

/-! ## [inplace_vector.capacity] Capacity and [inplace_vector.data] data -/

/-- [inplace_vector.capacity]/1: `reserve(n)`: does nothing; throws `bad_alloc` if `n > N`. -/
def InplaceVector.reserveSpec (N : Nat) : MemberSpec (InplaceVector α A) Nat Unit where
  pre := fun v n => n ≤ N
  effects s _ s' := s' = s
  returns := fun _ _ _ r => r = ()
  exspec := .only [.badAlloc]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.capacity]/1: `shrink_to_fit()`: does nothing, throws nothing. -/
def InplaceVector.shrinkToFitSpec : MemberSpec (InplaceVector α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s' = s
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.capacity]/2: `operator[](n)`: `\expects n < size()`. -/
def InplaceVector.getElem? (v : InplaceVector α A) (n : Nat) : Option α := v.elems[n]?

/-- [inplace_vector.capacity]/2. -/
def InplaceVector.opIndexSpec : MemberSpec (InplaceVector α A) Nat α where
  pre s a := a < s.size
  effects s _ s' := s' = s
  returns s a _ r := s.getElem? a = some r
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.data]/1: `data()`: a pointer to the first element, modelled as an
index; for an empty vector the result may be null but is modelled as index `0`. -/
def InplaceVector.data (v : InplaceVector α A) : InplaceVector.Iterator := 0

/-- [inplace_vector.data]/1: `[data(), data() + size())` is a valid range. -/
theorem InplaceVector.data_valid (v : InplaceVector α A) : v.Valid v.data := Nat.zero_le _

theorem InplaceVector.dataAdd_valid (v : InplaceVector α A) {n : Nat} (hn : n < v.size) :
    v.Valid (v.data + n) := by
  simp only [InplaceVector.Valid, InplaceVector.data, InplaceVector.size, Nat.zero_add]
  exact Nat.le_of_lt hn

/-- [inplace_vector.capacity]/3: `front()` / `back()`: `\expects !empty()`. -/
def InplaceVector.frontSpec : MemberSpec (InplaceVector α A) Unit α where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s
  returns s _ _ r := s.elems.head? = some r
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.capacity]/3: `back()`. -/
def InplaceVector.backSpec : MemberSpec (InplaceVector α A) Unit α where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s
  returns s _ _ r := s.elems.getLast? = some r
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-! ## [inplace_vector.modifiers] Modifiers -/

/-- [inplace_vector.modifiers]/1: `try_push_back(const T& x)`: appends `x` and returns
`some` the new state, or `none` if the vector is full. -/
def InplaceVector.tryPushBack {N : Nat} (v : InplaceVector α A) (x : α) : Option (InplaceVector α A) :=
  if v.elems.length < N then some ⟨v.elems ++ [x], v.alloc⟩ else none

/-- [inplace_vector.modifiers]/1: `push_back(const T& x)`: appends `x`; throws `bad_alloc`
if full. -/
def InplaceVector.pushBack (v : InplaceVector α A) (x : α) : InplaceVector α A :=
  ⟨v.elems ++ [x], v.alloc⟩

/-- [inplace_vector.modifiers]/1–2: the element is appended. -/
theorem InplaceVector.pushBack_elems (v : InplaceVector α A) (x : α) :
    (v.pushBack x).elems = v.elems ++ [x] := rfl

/-- [inplace_vector.modifiers]/1: `try_push_back` succeeds exactly when there is room. -/
theorem InplaceVector.tryPushBack_eq_some (v : InplaceVector α A) (x : α) (h : v.Invariant N)
    (hroom : v.elems.length < N) : (v.tryPushBack (N := N) x) = some (v.pushBack x) := by
  simp only [InplaceVector.tryPushBack, hroom, if_pos]
  rfl

/-- [inplace_vector.modifiers]/1: `try_push_back` fails when the vector is full. -/
theorem InplaceVector.tryPushBack_eq_none (v : InplaceVector α A) (x : α) (h : v.elems.length = N) :
    (v.tryPushBack (N := N) x) = none := by
  simp [InplaceVector.tryPushBack, h]

/-- [inplace_vector.modifiers]/1: `try_push_back` succeeds iff the vector is not full. -/
theorem InplaceVector.tryPushBack_isSome (v : InplaceVector α A) (x : α) (h : v.Invariant N) :
    (v.tryPushBack (N := N) x).isSome = true ↔ v.full N = false := by
  rcases Nat.lt_or_ge v.elems.length N with hl | hg
  · simp only [InplaceVector.tryPushBack, hl, if_pos, Option.isSome_some, true_iff]
    simp [InplaceVector.full, InplaceVector.size, Nat.ne_of_lt hl]
  · have he : v.elems.length = N := Nat.le_antisymm h hg
    simp only [InplaceVector.tryPushBack, Nat.not_lt.mpr hg, if_neg, Option.isSome_none, false_iff]
    simp [InplaceVector.full, InplaceVector.size, he]

/-- [inplace_vector.modifiers]/1: insertion never invalidates iterators: the elements of
the pre-state are a prefix of the elements of the post-state. -/
theorem InplaceVector.pushBack_prefix (v : InplaceVector α A) (x : α) :
    v.elems <+: (v.pushBack x).elems := ⟨[x], rfl⟩

/-- [inplace_vector.modifiers]/1: a successful `try_push_back` keeps every valid iterator valid. -/
theorem InplaceVector.tryPushBack_valid (v : InplaceVector α A) (x : α) (h : v.Invariant N)
    (hroom : v.elems.length < N) (it : InplaceVector.Iterator) (hit : v.Valid it) :
    ∃ w, (v.tryPushBack (N := N) x) = some w ∧ w.Valid it :=
  ⟨v.pushBack x, v.tryPushBack_eq_some x h hroom, by
    show it ≤ (v.elems ++ [x]).length
    rw [List.length_append]
    exact Nat.le_trans hit (Nat.le_succ _)⟩

/-- [inplace_vector.modifiers]/2: `push_back(const T& x)`: throws `bad_alloc` when full. -/
def InplaceVector.pushBackSpec (N : Nat) : MemberSpec (InplaceVector α A) α Unit where
  pre := fun _ _ => True
  effects v x v' := v' = v.pushBack x
  returns := fun _ _ _ r => r = ()
  exspec := .only [.badAlloc, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.modifiers]/3: `emplace_back(args...)`: throws `bad_alloc` when full. -/
def InplaceVector.emplaceBackSpec [EmplaceConstructible α Arg] (N : Nat) :
    MemberSpec (InplaceVector α A) Arg Unit where
  pre := fun _ _ => True
  effects v a v' := v' = v.pushBack (EmplaceConstructible.emplace a)
  returns := fun _ _ _ r => r = ()
  exspec := .only [.badAlloc, .other]
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.modifiers]/4: `pop_back()`: `\expects !empty()`. -/
def InplaceVector.popBack (v : InplaceVector α A) : InplaceVector α A :=
  ⟨v.elems.eraseIdx (v.size - 1), v.alloc⟩

/-- [inplace_vector.modifiers]/4: `pop_back` removes one element of a non-empty vector. -/
theorem InplaceVector.popBack_size (v : InplaceVector α A) (h : 0 < v.size) :
    v.popBack.size = v.size - 1 := by
  show (v.elems.eraseIdx (v.elems.length - 1)).length = v.elems.length - 1
  have h' : 0 < v.elems.length := h
  rw [List.length_eraseIdx_of_lt]
  omega

/-- [inplace_vector.modifiers]/4: `pop_back` keeps the other elements in place:
the new elements are a prefix of the old ones, so the remaining iterators stay valid. -/
theorem InplaceVector.popBack_prefix (v : InplaceVector α A) (h : 0 < v.size) :
    v.popBack.elems <+: v.elems := by
  simp only [InplaceVector.popBack, List.eraseIdx_eq_take_drop_succ, InplaceVector.size]
  have h' : 0 < v.elems.length := h
  have hl : v.elems.length - 1 + 1 = v.elems.length := by omega
  rw [hl, List.drop_length, List.append_nil]
  exact List.take_prefix _ _

/-- [inplace_vector.modifiers]/4. -/
def InplaceVector.popBackSpec : MemberSpec (InplaceVector α A) Unit Unit where
  pre s _ := 0 < s.size
  effects s _ s' := s' = s.popBack
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.modifiers]/5: `erase(pos)` removes the element at `pos` and returns
an iterator to the element that followed it; complexity linear in the distance from
`pos` to the end. The count (`1`) is recorded for the erasure clause. -/
def InplaceVector.erase (v : InplaceVector α A) (pos : Nat) : SizeType × InplaceVector α A :=
  if pos < v.size then (1, ⟨v.elems.eraseIdx pos, v.alloc⟩) else (0, v)

/-- [inplace_vector.modifiers]/5: `erase(pos)` removes one element and keeps the prefix. -/
theorem InplaceVector.erase_size (v : InplaceVector α A) (pos : Nat) (h : pos < v.size) :
    (v.erase pos).2.size = v.size - 1 := by
  simp only [InplaceVector.erase, h, if_pos]
  show (v.elems.eraseIdx pos).length = v.elems.length - 1
  have h' : pos < v.elems.length := h
  exact List.length_eraseIdx_of_lt h'

/-- [inplace_vector.modifiers]/5: the prefix before `pos` is kept in place. -/
theorem InplaceVector.erase_prefix (v : InplaceVector α A) (pos : Nat) (h : pos < v.size) :
    v.elems.take pos <+ (v.erase pos).2.elems := by
  simp only [InplaceVector.erase, h, if_pos]
  rw [List.eraseIdx_eq_take_drop_succ]
  exact List.sublist_append_left _ _

/-- [inplace_vector.modifiers]/5: the count returned by `erase` is `1` for a valid position. -/
theorem InplaceVector.erase_count (v : InplaceVector α A) (pos : Nat) (h : pos < v.size) :
    (v.erase pos).1 = 1 := by
  simp only [InplaceVector.erase, h, if_pos]

/-- [inplace_vector.modifiers]/5. -/
def InplaceVector.eraseSpec : MemberSpec (InplaceVector α A) Nat InplaceVector.Iterator where
  pre := fun _ _ => True
  effects s a s' := s' = (s.erase a).2
  returns s a _ r := r = a
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [inplace_vector.modifiers]/6: `erase(first, last)`: erases a range and returns its length. -/
def InplaceVector.eraseRange (v : InplaceVector α A) (first last : Nat) :
    SizeType × InplaceVector α A :=
  (last - first, ⟨v.elems.take first ++ v.elems.drop last, v.alloc⟩)

/-- [inplace_vector.modifiers]/6: `erase(first, last)` removes `last - first` elements. -/
theorem InplaceVector.eraseRange_size (v : InplaceVector α A) (first last : Nat) (h1 : first ≤ last)
    (h2 : last ≤ v.size) : (v.eraseRange first last).2.size = v.size - (last - first) := by
  show (v.elems.take first ++ v.elems.drop last).length = v.elems.length - (last - first)
  have h' : first ≤ v.elems.length := Nat.le_trans h1 h2
  have h2' : last ≤ v.elems.length := h2
  simp only [List.length_append, List.length_take, List.length_drop]
  rw [Nat.min_eq_left h']
  omega

/-- [inplace_vector.modifiers]/6: the count returned is the number of elements erased. -/
theorem InplaceVector.eraseRange_count (v : InplaceVector α A) (first last : Nat) :
    (v.eraseRange first last).1 = last - first := rfl

/-- [inplace_vector.modifiers]/6: the prefix before `first` is kept in place. -/
theorem InplaceVector.eraseRange_prefix (v : InplaceVector α A) (first last : Nat) :
    v.elems.take first <+ (v.eraseRange first last).2.elems := by
  simp only [InplaceVector.eraseRange]
  exact List.sublist_append_left _ _

/-- [inplace_vector.modifiers]/6. -/
def InplaceVector.eraseRangeSpec : MemberSpec (InplaceVector α A) (Nat × Nat) InplaceVector.Iterator where
  pre s a := a.1 ≤ a.2 ∧ a.2 ≤ s.size
  effects s a s' := s' = (s.eraseRange a.1 a.2).2
  returns s a _ r := r = a.1
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [inplace_vector.modifiers]/7: `swap(x)`: `noexcept`, constant; exchanges the contents. -/
def InplaceVector.swap (v w : InplaceVector α A) : InplaceVector α A × InplaceVector α A := (w, v)

/-- [inplace_vector.modifiers]/7: after `swap` the iterators of each vector are valid in
the other; no iterator is invalidated. -/
theorem InplaceVector.swap_valid (v w : InplaceVector α A) (it : InplaceVector.Iterator)
    (h : w.Valid it) : (v.swap w).1.Valid it := h

/-- [inplace_vector.modifiers]/7. -/
def InplaceVector.swapSpec : MemberSpec (InplaceVector α A × InplaceVector α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s' = s.1.swap s.2
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant

/-- [inplace_vector.modifiers]/8: `clear()`: destroys the elements; `size()` becomes `0`.
Never invalidates `end()`. -/
def InplaceVector.clear (v : InplaceVector α A) : InplaceVector α A := ⟨[], v.alloc⟩

/-- [inplace_vector.modifiers]/8. -/
theorem InplaceVector.clear_size (v : InplaceVector α A) : v.clear.size = 0 := rfl

/-- [inplace_vector.modifiers]/8: `clear` invalidates iterators to elements but keeps `end()`-like
iterators at index `0`. -/
theorem InplaceVector.clear_invalidates (v : InplaceVector α A) (it : InplaceVector.Iterator)
    (hit : 0 < it) : ¬ v.clear.Valid it := by
  intro h
  simp only [InplaceVector.Valid, InplaceVector.clear, InplaceVector.size] at h
  have h0 : it = 0 := Nat.le_zero.mp (by simpa using h)
  rw [h0] at hit
  exact absurd hit (by simp)

/-- [inplace_vector.modifiers]/8. -/
def InplaceVector.clearSpec : MemberSpec (InplaceVector α A) Unit Unit where
  pre := fun _ _ => True
  effects s _ s' := s' = s.clear
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun v _ => { Cost.zero with dtors := v.size }

/-- [inplace_vector.modifiers]/9: `try_insert(pos, x)`: inserts before `pos` and returns
`some` the iterator to the new element, or `none` if full. -/
def InplaceVector.tryInsert (v : InplaceVector α A) (pos : Nat) (x : α) (N : Nat) :
    Option (InplaceVector.Iterator × InplaceVector α A) :=
  if v.elems.length < N then some (pos, ⟨v.elems.take pos ++ (x :: v.elems.drop pos), v.alloc⟩)
  else none

/-- [inplace_vector.modifiers]/9: the elements before `pos` are kept in place by a
successful `try_insert`. -/
theorem InplaceVector.tryInsert_prefix (v : InplaceVector α A) (pos : Nat) (x : α) (N : Nat) :
    ∀ w, v.tryInsert pos x N = some w → v.elems.take pos <+ w.2.elems := by
  intro w hw
  simp only [InplaceVector.tryInsert] at hw
  split at hw
  · rename_i h
    cases hw
    simp only
    exact List.sublist_append_left _ _
  · simp at hw

/-- [inplace_vector.modifiers]/9: `try_insert` succeeds exactly when there is room. -/
theorem InplaceVector.tryInsert_isSome (v : InplaceVector α A) (pos : Nat) (x : α) (N : Nat) :
    (v.tryInsert pos x N).isSome = true ↔ v.elems.length < N := by
  simp only [InplaceVector.tryInsert]
  split <;> simp_all

/-- [inplace_vector.modifiers]/2: `try_emplace_back(args...)`: like `try_push_back` but
constructing the element in place; returns `T*` (modelled: the new state) or null. -/
def InplaceVector.tryEmplaceBack [EmplaceConstructible α Arg] {N : Nat} (v : InplaceVector α A)
    (a : Arg) : Option (InplaceVector α A) :=
  v.tryPushBack (N := N) (EmplaceConstructible.emplace a)

/-- [inplace_vector.modifiers]/4: `insert(position, x)`: inserts before `position`; throws
`bad_alloc` when full; returns an iterator to the new element. -/
def InplaceVector.insert (v : InplaceVector α A) (pos : Nat) (x : α) : InplaceVector α A :=
  ⟨v.elems.take pos ++ (x :: v.elems.drop pos), v.alloc⟩

/-- [inplace_vector.modifiers]/4: the prefix before `pos` is kept in place. -/
theorem InplaceVector.insert_prefix (v : InplaceVector α A) (pos : Nat) (x : α) :
    v.elems.take pos <+ (v.insert pos x).elems := List.sublist_append_left _ _

/-- [inplace_vector.modifiers]/4: `insert` adds exactly one element. -/
theorem InplaceVector.insert_size (v : InplaceVector α A) (pos : Nat) (x : α) :
    (v.insert pos x).size = v.size + 1 := by
  show (v.elems.take pos ++ (x :: v.elems.drop pos)).length = v.elems.length + 1
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons]
  omega

/-- [inplace_vector.modifiers]/4. -/
def InplaceVector.insertSpec (N : Nat) : MemberSpec (InplaceVector α A) (Nat × α) InplaceVector.Iterator where
  pre s a := a.1 ≤ s.size ∧ s.size < N
  effects s a s' := s' = s.insert a.1 a.2
  returns s a _ r := r = a.1
  exspec := .only [.badAlloc, .copyCtor]
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [inplace_vector.modifiers]/5: `try_insert(position, x)`: succeeds iff there is room;
returns the iterator to the new element. -/
def InplaceVector.tryInsertSpec (N : Nat) : MemberSpec (InplaceVector α A) (Nat × α) (Option InplaceVector.Iterator) where
  pre s a := a.1 ≤ s.size
  effects s a s' := True
  returns s a _ r := (InplaceVector.tryInsert s a.1 a.2 N).map Prod.fst = r
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .distanceToEnd

/-- [inplace_vector.modifiers]/6: `append_range(R&& rg)`: appends the elements; throws
`bad_alloc` when there is not enough room. -/
def InplaceVector.appendRange (v : InplaceVector α A) (rg : Range α) : InplaceVector α A :=
  ⟨v.elems ++ rg, v.alloc⟩

/-- [inplace_vector.modifiers]/6: `append_range` keeps the elements in place. -/
theorem InplaceVector.appendRange_prefix (v : InplaceVector α A) (rg : Range α) :
    v.elems <+: (v.appendRange rg).elems := ⟨rg, rfl⟩

/-- [inplace_vector.modifiers]/6. -/
def InplaceVector.appendRangeSpec (N : Nat) : MemberSpec (InplaceVector α A) (Range α) Unit where
  pre s rg := s.size + rg.length ≤ N
  effects s rg s' := s' = s.appendRange rg
  returns := fun _ _ _ r => r = ()
  exspec := .only [.badAlloc, .copyCtor, .moveCtor, .iteratorOp]
  onException := fun _ => .noEffects
  complexity := .linear .distance

/-- [inplace_vector.modifiers]/7: `try_append_range(R&& rg)`: does nothing (returns
`false from_range`) when there is not enough room. -/
def InplaceVector.tryAppendRange {N : Nat} (v : InplaceVector α A) (rg : Range α) :
    Option (InplaceVector α A) :=
  if v.size + rg.length ≤ N then some (v.appendRange rg) else none

/-- [inplace_vector.modifiers]/7: `try_append_range` succeeds iff the range fits. -/
theorem InplaceVector.tryAppendRange_isSome {N : Nat} (v : InplaceVector α A) (rg : Range α) :
    (v.tryAppendRange (N := N) rg).isSome = true ↔ v.size + rg.length ≤ N := by
  simp only [InplaceVector.tryAppendRange]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-! ## [inplace_vector.erasure] Erasure -/

/-- [inplace_vector.erasure]/1: `erase(c, value)` is equivalent to
`erase_if(c, [&](const auto& elem) { return elem == value; })`; returns the number erased. -/
def inplaceEraseIf (c : InplaceVector α A) (pred : α → Bool) : SizeType × InplaceVector α A :=
  let kept := listRemove pred c.elems
  (c.size - kept.length, ⟨kept, c.alloc⟩)

/-- [inplace_vector.erasure]/1. -/
def inplaceErase [DecidableEq α] (c : InplaceVector α A) (value : α) : SizeType × InplaceVector α A :=
  inplaceEraseIf c (fun e => decide (e = value))

/-- [inplace_vector.erasure]/1: `erase` is `erase_if` with the equality predicate. -/
theorem inplaceErase_eq_eraseIf [DecidableEq α] (c : InplaceVector α A) (value : α) :
    inplaceErase c value = inplaceEraseIf c (fun e => decide (e = value)) := rfl

/-- [inplace_vector.erasure]/1–2: the elements left are exactly those for which the
predicate is false. -/
theorem inplaceEraseIf_keep (c : InplaceVector α A) (pred : α → Bool) (y : α) :
    y ∈ (inplaceEraseIf c pred).2.elems ↔ (y ∈ c.elems ∧ pred y = false) :=
  listRemove_mem pred c.elems y

/-- [inplace_vector.erasure]/1–2: the count returned is the number of elements erased. -/
theorem inplaceEraseIf_count (c : InplaceVector α A) (pred : α → Bool) :
    (inplaceEraseIf c pred).1 + (inplaceEraseIf c pred).2.size = c.size := by
  have h := listRemove_count pred c.elems
  have hle : (listRemove pred c.elems).length ≤ c.elems.length := by
    have h' := h
    omega
  simp only [inplaceEraseIf, InplaceVector.size]
  exact Nat.sub_add_cancel hle

/-- [inplace_vector.erasure]/1–2: erasure keeps the relative order: the remaining elements
form a sublist of the original sequence. -/
theorem inplaceEraseIf_sublist (c : InplaceVector α A) (pred : α → Bool) :
    (inplaceEraseIf c pred).2.elems <+ c.elems := by
  simp only [inplaceEraseIf]
  exact listRemove_sublist pred c.elems

/-- [inplace_vector.erasure]/2: `erase_if`: linear in `size()`; throws what the predicate throws. -/
def InplaceVector.eraseIfSpec : MemberSpec (InplaceVector α A) (α → Bool) SizeType where
  pre := fun _ _ => True
  effects c p s' := s' = (inplaceEraseIf c p).2
  returns c p _ r := r = (inplaceEraseIf c p).1
  exspec := .only [.predicate, .other]
  onException := fun _ => .unspecified
  complexity := .linear .size

end CppStd.Containers.Part05
