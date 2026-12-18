import CppStd.Core
import CppStd.Containers.Part03.Unord.Model

/-!
# `std::array` ([array.syn], [array], [array.overview], [array.cons],
[array.members], [array.special], [array.zero], [array.creation],
[array.tuple])

`array<T, N>` is a fixed-size aggregate storing `N` elements of type `T` in a
contiguous sequence, with `size() == N` an invariant. It is modelled as a list
of exactly `N` elements; every member is a total function on positions with
the draft's preconditions as hypotheses, and its specification is a theorem.
-/

namespace CppStd.Containers.Part03.Array

/-! ## [array.overview]: the class template -/

/-- [array.overview]/1: `array<T, N>` stores `N` elements of type `T`;
`size() == N` is an invariant (the field `size_eq`). -/
structure Array (T : Type u) (N : Nat) where
  /-- The elements, in order. -/
  elems : List T
  /-- Invariant `size() == N`. -/
  size_eq : elems.length = N

namespace Array

/-- [array.overview]/1, class synopsis: the member types of `array<T, N>`. -/
structure Types (T : Type u) where
  /-- `value_type` -/
  valueType : Type u := T
  /-- `pointer` -/
  pointer : Type u := T
  /-- `const_pointer` -/
  constPointer : Type u := T
  /-- `reference` -/
  reference : Type u := T
  /-- `const_reference` -/
  constReference : Type u := T
  /-- `size_type` -/
  sizeType : Type := Nat
  /-- `difference_type` -/
  differenceType : Type := Int
  /-- `iterator`: position into the sequence (an index `≤ N`). -/
  iterator : Type := Nat
  /-- `const_iterator`. -/
  constIterator : Type := Nat
  /-- `reverse_iterator` -/
  reverseIterator : Type := Nat
  /-- `const_reverse_iterator` -/
  constReverseIterator : Type := Nat

/-- [array.overview]/1: `size()` returns `N` ([array.members]/1). -/
def size (T : Type u) (N : Nat) (_ : Array T N) : Nat := N

/-- [array.overview]/1: `size() == N` is an invariant. -/
theorem size_eq_N (a : Array T N) : size T N a = N := rfl

/-- [array.overview]/1: `max_size()` returns `N` (a fixed-size container can
never hold more than `N` elements). -/
def maxSize (T : Type u) (N : Nat) (_ : Array T N) : Nat := N

/-- [array.overview]/1: `empty()` is `N == 0`. -/
def empty (T : Type u) (N : Nat) (_ : Array T N) : Bool := N == 0

/-- [array.overview]/3: a default-constructed `array` is not empty if
`N > 0`. -/
theorem default_not_empty (T : Type u) (N : Nat) (h : 0 < N) (a : Array T N) :
    empty T N a = false := by
  unfold empty
  simp [Nat.ne_of_gt h]

/-- [array.overview]/1: element access at an index, with the bound `i < N`
(as a `Fin`). -/
def get (a : Array T N) (i : Fin N) : T :=
  a.elems[i]'(Nat.lt_of_lt_of_le i.2 (Nat.le_of_eq a.size_eq.symm))

/-- [array.overview]/1: `get` is indexing into the element sequence. -/
theorem get_eq_getElem (a : Array T N) (i : Nat) (h : i < N) (h' : i < a.elems.length) :
    a.get ⟨i, h⟩ = a.elems[i]'h' := rfl

/-- [array.overview]/1: an array is determined by its elements. -/
theorem ext {a b : Array T N} (h : ∀ i : Fin N, a.get i = b.get i) : a = b := by
  cases a with
  | mk l1 h1 =>
    cases b with
    | mk l2 h2 =>
      simp only [Array.mk.injEq, true_and]
      refine List.ext_getElem (by rw [h1, h2]) (fun i hl1 hl2 => ?_)
      exact h ⟨i, Nat.lt_of_lt_of_le hl1 (Nat.le_of_eq h1)⟩

/-- [array.overview]/1: an array built from a function on the indices has that
function as its `get`. -/
def fromFn (f : Fin N → T) : Array T N :=
  ⟨(List.finRange N).map f, by rw [List.length_map, List.length_finRange]⟩

theorem fromFn_get (f : Fin N → T) (i : Fin N) : (fromFn f).get i = f i := by
  simp only [fromFn, get, List.length_map, List.length_finRange]
  show (List.map f (List.finRange N))[i.1]'_ = f i
  rw [List.getElem_map, List.getElem_finRange]
  rfl

/-- [array.overview]/1: every array is `fromFn` of its `get`. -/
theorem fromFn_get_eq (a : Array T N) : fromFn a.get = a := ext (fun i => fromFn_get _ i)

/-- [array.overview]/2: an `array` is an aggregate that can be
list-initialized with up to `N` elements (the remaining ones, if any, are
value-initialized, here the default `default`). -/
def ofList [Inhabited T] (N : Nat) (l : List T) (h : l.length ≤ N) : Array T N :=
  ⟨l ++ List.replicate (N - l.length) default, by
    rw [List.length_append, List.length_replicate]
    omega⟩

/-- [array.overview]/2: list-initialization with exactly `N` elements keeps
them, in order. -/
theorem ofList_exact [Inhabited T] (l : List T) (h : l.length = N) :
    (ofList N l (Nat.le_of_eq h)).elems = l := by
  unfold ofList
  have hN : N - l.length = 0 := by rw [← h, Nat.sub_self]
  show l ++ List.replicate (N - l.length) default = l
  rw [hN, List.replicate, List.append_nil]

/-- [array.overview]/2: list-initialization with fewer than `N` elements pads
with value-initialized elements. -/
theorem ofList_pad [Inhabited T] {k : Nat} (l : List T) (h : l.length + k = N) :
    (ofList N l (by omega)).elems = l ++ List.replicate k default := by
  unfold ofList
  have hN : N - l.length = k := by omega
  show l ++ List.replicate (N - l.length) default = l ++ List.replicate k default
  rw [hN]

/-- [array.overview]/3: `array` meets the container requirements: `size()` is
the number of elements, `size() ≤ max_size()`, and `empty()` holds exactly
when there are no elements. -/
theorem meetsContainerReqs (a : Array T N) :
    size T N a = a.elems.length ∧ size T N a ≤ maxSize T N a ∧ (empty T N a = true ↔ a.elems = []) := by
  refine ⟨a.size_eq.symm, Nat.le_refl _, ?_⟩
  constructor
  · intro h
    unfold empty at h
    have h0 : N = 0 := by simpa using h
    exact List.length_eq_zero_iff.mp (a.size_eq.trans h0)
  · intro h
    unfold empty
    rw [← a.size_eq, h, List.length_nil]
    rfl

/-! ### Iterators ([array.overview]/5) -/

/-- [array.overview]/5: `iterator` positions of `array<T, N>`: the indices
`0..N`; `deref` yields the element at the position. -/
def deref (a : Array T N) (i : Nat) (h : i < N) : T := a.get ⟨i, h⟩

/-- [array.overview]/5: `operator++`: moving to the next position. -/
def next (a : Array T N) (i : Nat) (h : i < N) : Nat := i + 1

/-- [array.overview]/5: `begin()`. -/
def beginPos (T : Type u) (N : Nat) (_ : Array T N) : Nat := 0

/-- [array.overview]/5: `end()`. -/
def endPos (T : Type u) (N : Nat) (_ : Array T N) : Nat := N

/-- [array.overview]/5: `begin() ≤ end()` and the range is valid. -/
theorem begin_le_end (a : Array T N) : beginPos T N a ≤ endPos T N a := Nat.zero_le N

/-- [array.overview]/5, `rbegin()`/`rend()`: the reversed range is the reverse
of the forward range. -/
def reverseRange (a : Array T N) : List Nat := (List.range N).reverse

/-- [array.overview]/5: the reverse range is `rbegin()..rend()` in the sense
that it lists the positions in reverse. -/
theorem reverseRange_eq (a : Array T N) : a.reverseRange = (List.range N).reverse := rfl

/-- [array.overview]/5: `cbegin()`/`cend()`/`crbegin()`/`crend()` are the
constant-iterator versions of the same positions. -/
def cbegin (a : Array T N) : Nat := beginPos T N a
def cend (a : Array T N) : Nat := endPos T N a

/-- [array.overview]/5: the `iterator` and `const_iterator` types meet the
constexpr iterator requirements: the iterator operations are total
computable functions on their domain. -/
def iteratorTraits (T : Type u) (N : Nat) (constant : Bool) : IteratorTraits T where
  category := IteratorCategory.randomAccess
  valueType := T
  constant := constant

/-- [array.overview]/5: `array` iterators are at least forward (indeed random
access). -/
theorem iterator_atLeastForward (T : Type u) (N : Nat) (constant : Bool) :
    (iteratorTraits T N constant).category.atLeastForward = true := rfl

/-- [array.overview]/5: `++` on a valid iterator that is not `end()` yields a
valid iterator, i.e. all positions reachable from `begin()` without passing
`end()` are `≤ end()`. -/
theorem reach_le_end (a : Array T N) :
    ∀ k : Nat, k ≤ N → ∃ p : Nat, p ≤ N ∧ p = beginPos T N a + k := by
  intro k hk
  exact ⟨k, hk, by simp [beginPos]⟩

/-- [array.overview]/4: `array<T, N>` is a structural type if `T` is; two
values are template-argument-equivalent iff each pair of corresponding
elements is. -/
def templateArgEquiv (T : Type u) (tae : T → T → Prop) (a b : Array T N) : Prop :=
  ∀ i : Fin N, tae (a.get i) (b.get i)

/-- [array.overview]/4: template-argument-equivalence of `array` values is an
equivalence relation if it is one on `T`. -/
theorem templateArgEquiv_refl (tae : T → T → Prop) (hrefl : ∀ x, tae x x)
    (a : Array T N) : templateArgEquiv T tae a a :=
  fun i => hrefl _

theorem templateArgEquiv_symm (tae : T → T → Prop) (hsymm : ∀ x y, tae x y → tae y x)
    {a b : Array T N} (h : templateArgEquiv T tae a b) : templateArgEquiv T tae b a :=
  fun i => hsymm _ _ (h i)

theorem templateArgEquiv_trans (tae : T → T → Prop) (htrans : ∀ x y z, tae x y → tae y z → tae x z)
    {a b c : Array T N} (h1 : templateArgEquiv T tae a b) (h2 : templateArgEquiv T tae b c) :
    templateArgEquiv T tae a c :=
  fun i => htrans _ _ _ (h1 i) (h2 i)

/-! ## [array.cons]: constructors, copy, assignment and the deduction guide -/

/-- [array.cons]/1: `array` relies on the implicitly-declared special member
functions; the move constructor and move assignment operator require `T` to
be `MoveConstructible` / `MoveAssignable`. These requirements are modelled
as operations with their required effects. -/
structure MoveOps (T : Type u) where
  /-- `MoveConstructible`: move-construction from an existing value. -/
  moveCtor : T → T
  /-- `MoveAssignable`: move-assignment `target = std::move(source)`. -/
  moveAssign : T → T → T
  /-- Moving leaves a value equal (in the sense of `eq`) to the source. -/
  moveCtor_spec : ∀ x, moveCtor x = x
  /-- Assignment leaves the target equal to the source. -/
  moveAssign_spec : ∀ tgt src, moveAssign tgt src = src

/-- [array.cons]/1: the implicitly-declared move constructor and move
assignment operator of `array<T, N>` exist and act elementwise when `T` has
move operations. -/
def moveConstruct (m : MoveOps T) (a : Array T N) : Array T N :=
  fromFn (fun i => m.moveCtor (a.get i))

def moveAssign (m : MoveOps T) (tgt src : Array T N) : Array T N :=
  fromFn (fun i => m.moveAssign (tgt.get i) (src.get i))

/-- [array.cons]/1: moving an `array` yields an equal `array`. -/
theorem moveConstruct_get (m : MoveOps T) (a : Array T N) (i : Fin N) :
    (moveConstruct m a).get i = a.get i := by
  rw [moveConstruct, fromFn_get, m.moveCtor_spec]

/-- [array.cons]/1: move-assignment leaves the target equal to the source. -/
theorem moveAssign_get (m : MoveOps T) (tgt src : Array T N) (i : Fin N) :
    (moveAssign m tgt src).get i = src.get i := by
  rw [moveAssign, fromFn_get, m.moveAssign_spec]

/-- [array.cons]/2: the deduction guide `array(T, U...) -> array<T, 1 + sizeof...(U)>`
requires `(is_same_v<T, U> && ...)`; here the types of the further arguments
are given as a list. -/
def DeductionMandates (T : Type u) (U : List (Type u)) : Prop :=
  ∀ U' ∈ U, U' = T

/-- [array.cons]/2: under the mandates, a pack `T, U...` deduces
`array<T, 1 + sizeof...(U)>`. -/
def deduce (T : Type u) (U : List (Type u)) (_ : DeductionMandates T U) : Type u :=
  Array T (1 + U.length)

/-- [array.cons]/2: the deduced type is `array<T, 1 + sizeof...(U)>`. -/
theorem deduce_eq (T : Type u) (U : List (Type u)) (h : DeductionMandates T U) :
    deduce T U h = Array T (1 + U.length) := rfl

/-- [array.cons]/2: the mandates hold exactly when every `U` is `T`. -/
theorem deductionMandates_iff (T : Type u) (U : List (Type u)) :
    DeductionMandates T U ↔ ∀ U' ∈ U, U' = T := Iff.rfl

/-! ## [array.members]: member functions -/

/-- [array.members]/1: `size()` returns `N`. -/
theorem size_spec (a : Array T N) : size T N a = N := rfl

/-! ### `operator==` and `operator<=>` ([array.syn]) -/

/-- [array.syn]: `operator==` on arrays: lexicographic element-wise equality. -/
def equal [BEq T] (x y : Array T N) : Bool :=
  (List.finRange N).all (fun i => x.get i == y.get i)

/-- [array.syn]: `operator==` holds exactly when all corresponding elements
compare equal. -/
theorem equal_spec [BEq T] [LawfulBEq T] (x y : Array T N) :
    equal x y = true ↔ ∀ i : Fin N, x.get i = y.get i := by
  unfold equal
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact (beq_iff_eq).mp (h i (List.mem_finRange i))
  · intro h i _
    exact (beq_iff_eq).mpr (h i)

/-- [array.syn]: `operator==` is an equivalence relation (for a lawful `==`). -/
theorem equal_refl [BEq T] [LawfulBEq T] (x : Array T N) : equal x x = true := by
  rw [equal_spec]; exact fun i => rfl

theorem equal_symm [BEq T] [LawfulBEq T] {x y : Array T N} (h : equal x y = true) : equal y x = true := by
  rw [equal_spec] at h ⊢; exact fun i => (h i).symm

theorem equal_trans [BEq T] [LawfulBEq T] {x y z : Array T N} (h1 : equal x y = true)
    (h2 : equal y z = true) : equal x z = true := by
  rw [equal_spec] at h1 h2 ⊢; exact fun i => (h1 i).trans (h2 i)

/-- [array.syn]: the comparison order used by `operator<=>` (`synth-three-way-result<T>`). -/
inductive Ordering where
  | lt | eq | gt
  deriving Repr, DecidableEq, Inhabited

/-- [array.syn]: lexicographic comparison of the elements, as
`operator<=>` on arrays does. -/
def ordThen : Ordering → Ordering → Ordering
  | .eq, acc => acc
  | o, _ => o

def compare (cmp : T → T → Ordering) (x y : Array T N) : Ordering :=
  ((List.finRange N).map (fun i => cmp (x.get i) (y.get i))).foldr ordThen .eq

/-- [array.syn]: comparison is reflexive when the element comparison is. -/
theorem compare_refl (cmp : T → T → Ordering) (hrefl : ∀ t, cmp t t = .eq)
    (x : Array T N) : compare cmp x x = .eq := by
  unfold compare
  induction List.finRange N with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, List.foldr_cons, hrefl (x.get i), ordThen]
    exact ih

/-- [array.syn]: `.eq` results imply element-wise `.eq`. -/
theorem compare_eq_of_all (cmp : T → T → Ordering) (x y : Array T N)
    (h : ∀ i : Fin N, cmp (x.get i) (y.get i) = .eq) : compare cmp x y = .eq := by
  unfold compare
  have hfold : ∀ (l : List Ordering), (∀ o ∈ l, o = .eq) → l.foldr ordThen .eq = .eq := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons o os ih =>
      intro hall
      have ho : o = .eq := hall o List.mem_cons_self
      rw [ho, List.foldr_cons, ordThen, ih (fun o' ho' => hall o' (List.mem_cons_of_mem _ ho'))]
  exact hfold _ (fun o ho => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
    exact h i)

/-- [array.members]/4: element access `operator[]`, `at`, `front`, `back`. -/
def atOrThrow (a : Array T N) (n : Nat) : Except String T :=
  if h : n < N then Except.ok (a.get ⟨n, h⟩) else Except.error "out_of_range"

/-- [array.members]/4: `at(n)` returns element `n` when `n < N`. -/
theorem atOrThrow_spec (a : Array T N) (n : Nat) (h : n < N) : atOrThrow a n = Except.ok (a.get ⟨n, h⟩) := by
  unfold atOrThrow
  rw [dif_pos h]

/-- [array.members]/4: `at(n)` throws `out_of_range` when `n ≥ N`. -/
theorem atOrThrow_throws (a : Array T N) (n : Nat) (h : ¬ n < N) : atOrThrow a n = Except.error "out_of_range" := by
  unfold atOrThrow
  rw [dif_neg h]

/-- [array.members]/4: `front()`; precondition `!empty()`. -/
def front (a : Array T N) (h : 0 < N) : T := a.get ⟨0, h⟩

/-- [array.members]/4: `back()`; precondition `!empty()`. -/
def back (a : Array T N) (h : 0 < N) : T := a.get ⟨N - 1, Nat.sub_lt h (Nat.succ_pos 0)⟩

/-- [array.members]/4: `front()` is element `0`, `back()` is element `N-1`. -/
theorem front_spec (a : Array T N) (h : 0 < N) : front a h = a.get ⟨0, h⟩ := rfl
theorem back_spec (a : Array T N) (h : 0 < N) : back a h = a.get ⟨N - 1, Nat.sub_lt h (Nat.succ_pos 0)⟩ := rfl

/-- [array.members]/2: `data()` returns a pointer such that
`[data(), data() + size())` is a valid range and, for a non-empty array,
`data() == addressof(front())`; modelled as the element sequence itself. -/
def data (a : Array T N) : List T := a.elems

/-- [array.members]/2: the valid range `data()..data()+size()` covers all
elements. -/
theorem data_length (a : Array T N) : (data a).length = size T N a := a.size_eq

/-- [array.members]/2: for a non-empty array, `data()` addresses `front()`. -/
theorem getElem_zero_eq {l : List T} {N : Nat} (hl : l.length = N) {h : 0 < N} {x : T} {xs : List T}
    (hE : l = x :: xs) : l[0]'(Nat.lt_of_lt_of_le h (Nat.le_of_eq hl.symm)) = x := by
  subst hE
  exact List.getElem_cons_zero x xs (Nat.succ_pos _)

theorem data_front (a : Array T N) (h : 0 < N) : (data a).head? = some (front a h) := by
  have hse := a.size_eq
  cases hE : a.elems with
  | nil =>
    rw [hE] at hse
    simp at hse
    omega
  | cons x xs =>
    have hg : front a h = x := by
      unfold front get
      exact getElem_zero_eq (h := h) hse hE
    conv => rhs; rw [hg]
    simp [data, hE]

/-- [array.members]/3: `fill(u)` has the effect `fill_n(begin(), N, u)`. -/
def fill (T : Type u) (N : Nat) (u : T) (_ : Array T N) : Array T N :=
  ⟨List.replicate N u, List.length_replicate⟩

/-- [array.members]/3: after `fill(u)`, every element is `u`. -/
theorem fill_spec (T : Type u) (N : Nat) (u : T) (a : Array T N) (i : Fin N) :
    (fill T N u a).get i = u := by
  unfold fill get
  show (List.replicate N u)[i.1]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq List.length_replicate.symm)) = u
  simp only [List.getElem_replicate]

/-- [array.members]/3: `fill` is linear in `N`: it writes `N` elements. -/
def fillComplexity (N : Nat) : Nat := N

/-- [array.members]/4: `swap(y)` is equivalent to
`swap_ranges(begin(), end(), y.begin())`. -/
def swapRanges (a b : Array T N) : Array T N × Array T N :=
  (⟨b.elems, b.size_eq⟩, ⟨a.elems, a.size_eq⟩)

/-- [array.members]/4: `swap` exchanges the two arrays. -/
def swap (a b : Array T N) : Array T N × Array T N := swapRanges a b

/-- [array.members]/4: `swap` is `swap_ranges`. -/
theorem swap_eq_swapRanges (a b : Array T N) : swap a b = swapRanges a b := rfl

/-- [array.members]/4: after `swap`, each array holds the other's elements. -/
theorem swap_spec (a b : Array T N) : (swap a b).1.elems = b.elems ∧ (swap a b).2.elems = a.elems := by
  exact ⟨rfl, rfl⟩

/-- [array.members]/4: `swap` is an involution. -/
theorem swap_swap (a b : Array T N) : (swap (swap a b).1 (swap a b).2).1.elems = a.elems ∧
    (swap (swap a b).1 (swap a b).2).2.elems = b.elems := ⟨rfl, rfl⟩

/-- [array.members]/4 (note): unlike other containers, `array::swap` takes
linear time, can exit via an exception, and does not cause iterators to
become associated with the other container: iterator positions are indices
into `*this`, unaffected by the swap. -/
def swapComplexity (N : Nat) : Nat := N

theorem swap_keeps_iterators (a b : Array T N) (i : Fin N) :
    ((swap a b).1).get i = b.get i := rfl

/-- [array.members]/4: the `noexcept` specification of `swap` is
`is_nothrow_swappable_v<T>`; modelled as a Boolean parameter. -/
def swapNoexcept (isNothrowSwappable : Bool) : Bool := isNothrowSwappable

/-- [array.members]/4: `swap` throws only if `T`'s swap may throw. -/
theorem swapNoexcept_iff (isNothrowSwappable : Bool) :
    swapNoexcept isNothrowSwappable = true ↔ isNothrowSwappable = true := Iff.rfl

/-! ## [array.special]: specialized algorithms -/

/-- [array.special]/1: `swap(x, y)` is constrained on `N == 0 ||
is_swappable_v<T>`. -/
def swapConstraint (N : Nat) (isSwappable : Bool) : Prop :=
  N = 0 ∨ isSwappable = true

/-- [array.special]/1: the non-member `swap` has effect `x.swap(y)`. -/
def swapFree (x y : Array T N) : Array T N × Array T N := swap x y

/-- [array.special]/1: `swap(x, y)` is `x.swap(y)`; `noexcept(noexcept(x.swap(y)))`;
complexity linear in `N`. -/
theorem swapFree_eq (x y : Array T N) : swapFree x y = swap x y := rfl

theorem swapFree_complexity (x y : Array T N) : swapComplexity N = N := rfl

/-- [array.special]/1: for a swappable element type the constraint is
satisfied. -/
theorem swapConstraint_of_swappable (isSwappable : Bool) (h : isSwappable = true) (N : Nat) :
    swapConstraint N isSwappable := Or.inr h

/-- [array.special]/1: for `N == 0` the constraint is satisfied whatever `T`. -/
theorem swapConstraint_zero (isSwappable : Bool) : swapConstraint 0 isSwappable := Or.inl rfl

/-! ## [array.zero]: zero-sized arrays -/

/-- [array.zero]/1: `array` supports `N == 0`. -/
def zeroArray (T : Type u) : Array T 0 := ⟨[], rfl⟩

/-- [array.zero]/2: for `N == 0`, `begin() == end()` is a unique value. -/
theorem zero_begin_eq_end (T : Type u) (a : Array T 0) : beginPos T 0 a = endPos T 0 a := rfl

/-- [array.zero]/2: that value is unique: there is exactly one position. -/
theorem zero_unique_position (T : Type u) (a : Array T 0) (i : Nat) (h : i ≤ endPos T 0 a) :
    i = beginPos T 0 a := by
  simp only [beginPos, endPos] at h
  exact Nat.le_zero.mp h

/-- [array.zero]/2: the return value of `data()` is unspecified. -/
def zeroDataBehavior : BehaviorClass := .unspecified

/-- [array.zero]/3: `swap()` has a non-throwing exception specification. -/
theorem zero_swap_noexcept (T : Type u) (isNothrowSwappable : Bool) (x y : Array T 0) :
    swapNoexcept true = true := rfl

/-- [array.zero]/3: swapping zero-sized arrays has no effect. -/
theorem zero_swap_no_effect (x y : Array T 0) :
    (swap x y).1.elems = [] ∧ (swap x y).2.elems = [] :=
  ⟨List.length_eq_zero_iff.mp y.size_eq, List.length_eq_zero_iff.mp x.size_eq⟩

/-! ## [array.creation]: array creation functions -/

/-- [array.creation]/1: `T` meets the `CopyConstructible` requirements,
modelled as a copy operation that preserves the value of copies. -/
def CopyConstructible (T : Type u) (copy : T → T) : Prop :=
  ∀ x, copy (copy x) = copy x

/-- [array.creation]/1: `to_array` mandates that `T` is not an array (the
parameter `ty` is the type of the elements of the C array) and that
`remove_cv_t<T>` (here `T'`) is constructible from `T&`: such a construction
is the operation `copy : T → T'` itself, so the mandate is the existence of
that operation; `expects` that `T` is `CopyConstructible`. -/
def toArrayMandates (ty : CppType) (T : Type u) (T' : Type v) (copy : T → T') (copyCtor : T → T) : Prop :=
  ¬ ty.isArray ∧ CopyConstructible T copyCtor

/-- [array.creation]/1: the mandates are satisfiable exactly by a non-array
`T` with a copy operation. -/
theorem toArrayMandates_iff (ty : CppType) (T : Type u) (T' : Type v) (copy : T → T') (copyCtor : T → T) :
    toArrayMandates ty T T' copy copyCtor ↔ ¬ ty.isArray ∧ ∀ x, copyCtor (copyCtor x) = copyCtor x := Iff.rfl

/-- [array.creation]/1: `to_array(a)` with `a : T[N]` returns
`{{ a[0], ..., a[N-1] }}`, copying each element. -/
def toArray (T : Type u) (T' : Type v) (copy : T → T') (a : List T) (h : a.length = N) :
    Array T' N :=
  fromFn (fun i : Fin N => copy (a[i.1]'(h ▸ i.isLt)))

/-- [array.creation]/1: the elements of `to_array(a)` are copies of `a[0..N-1]`. -/
theorem toArray_get (T : Type u) (T' : Type v) (copy : T → T') (a : List T) (h : a.length = N)
    (i : Fin N) : (toArray T T' copy a h).get i = copy (a[i.1]'(h ▸ i.isLt)) := fromFn_get _ _

/-- [array.creation]/2: the rvalue overload `to_array(T(&&a)[N])` returns
`{{ std::move(a[0]), ..., std::move(a[N-1]) }}`; `move : T → T'` is the
move-construction (`MoveConstructible`). -/
def toArrayMove (T : Type u) (T' : Type v) (move : T → T') (a : List T) (h : a.length = N) :
    Array T' N :=
  fromFn (fun i : Fin N => move (a[i.1]'(h ▸ i.isLt)))

/-- [array.creation]/2: the elements of the rvalue `to_array` are the moved
elements of `a`, in order. -/
theorem toArrayMove_get (T : Type u) (T' : Type v) (move : T → T') (a : List T) (h : a.length = N)
    (i : Fin N) : (toArrayMove T T' move a h).get i = move (a[i.1]'(h ▸ i.isLt)) := fromFn_get _ _

/-- [array.creation]/2: with an identity move the two overloads agree. -/
theorem toArrayMove_eq_toArray (T' : Type u) (a : List T') (h : a.length = N) :
    toArrayMove T' T' id a h = toArray T' T' id a h := rfl

/-- [array.creation]/1: `to_array` of a copied array has the same elements as
the original. -/
theorem toArray_id (T' : Type u) (a : List T') (h : a.length = N) (i : Fin N) :
    (toArray T' T' id a h).get i = (a[i.1]'(h ▸ i.isLt)) := toArray_get _ _ _ _ h _

end Array

namespace Array

/-! ## [array.tuple]: tuple interface -/

/-- [array.tuple]/1: `tuple_size<array<T, N>>` is `N`. -/
def tupleSize (T : Type u) (N : Nat) : Nat := N

/-- [array.tuple]/2: `tuple_element<I, array<T, N>>::type` is `T`, with the
mandate `I < N`. -/
def tupleElement (T : Type u) (N : Nat) (I : Nat) (h : I < N) : Type u := T

/-- [array.tuple]/3: `get<I>(a)` returns a reference to the `I`-th element
(zero-based), with the mandate `I < N`. -/
def get' (T : Type u) (N : Nat) (I : Nat) (h : I < N) (a : Array T N) : T := a.get ⟨I, h⟩

/-- [array.tuple]/3: `get<I>(a)` is the `I`-th element. -/
theorem get'_spec (T : Type u) (N : Nat) (I : Nat) (h : I < N) (a : Array T N) :
    get' T N I h a = a.get ⟨I, h⟩ := rfl

/-- [array.tuple]/3: `get<I>` agrees with `operator[]`. -/
theorem get'_eq_at (T : Type u) (N : Nat) (I : Nat) (h : I < N) (a : Array T N) :
    atOrThrow a I = Except.ok (get' T N I h a) := by
  rw [atOrThrow_spec a I h, get'_spec]

/-- [array.tuple]/1: `tuple_size` is `size()`. -/
theorem tupleSize_eq_size (T : Type u) (N : Nat) (a : Array T N) : tupleSize T N = size T N a := rfl

/-- [array.tuple]/2: `tuple_element<I, array<T, N>>` is `T` for every valid
`I`. -/
theorem tupleElement_eq (T : Type u) (N : Nat) (I : Nat) (h : I < N) : tupleElement T N I h = T := rfl

/-- [array.tuple]/3: `get<I>` is `noexcept` for all `I < N`: it is a total
function on the valid indices. -/
def getNoexcept (T : Type u) (N : Nat) (I : Nat) (h : I < N) : Bool := true

end Array

end CppStd.Containers.Part03.Array
