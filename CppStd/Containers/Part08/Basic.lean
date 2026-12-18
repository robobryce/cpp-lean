import CppStd.Core

/-!
# Container adaptors: the shared model

`queue`, `stack` and `priority_queue` are container adaptors: each holds a
sequence container `c` and forwards its operations to it. This file fixes
what a "sequence container" is for this unit, as an abstract state `σ` with
the operations and laws of [container.reqmts] and [sequence.reqmts]
(parameters of this unit, which does not own those subclauses), together
with a `list`-shaped instance used for the checks.
-/

namespace CppStd.Containers.Part08

/-- A sequence container as the adaptors need it ([queue.defn]/1,
[stack.general]/1, [priqueue.overview]/1): an abstract state `σ` holding
values of type `α` and the operations the adaptors forward to. The laws
are the container requirements ([container.reqmts], [sequence.reqmts]).
`A` is the allocator type of the allocator-aware constructors
([allocator.uses.construction]); `usesAllocator` is
`uses_allocator_v<Container, A>` ([allocator.uses]). -/
structure SeqContainer (A α σ : Type) where
  /-- `uses_allocator_v<Container, A>` ([allocator.uses]). -/
  usesAllocator : Bool
  /-- `is_swappable_v<Container>` ([concept.swappable]). -/
  isSwappable : Bool
  /-- `is_nothrow_swappable_v<Container>`. -/
  nothrowSwappable : Bool
  /-- The default-constructed container `Container()`. -/
  default : σ
  /-- `empty()`: `size() == 0`. -/
  empty : σ → Bool
  size : σ → Nat
  /-- `front()`; `none` if the container is empty (calling it then has
  undefined behavior, [container.reqmts] precondition). -/
  front : σ → Option α
  /-- `back()`. -/
  back : σ → Option α
  push_back : σ → α → σ
  pop_front : σ → σ
  pop_back : σ → σ
  /-- Whether `c.append_range(rg)` is a valid expression ([queue.mod]/1). -/
  hasAppendRange : Bool
  append_range : σ → List α → σ
  /-- `swap(c, d)` using `std::swap`: the two states are exchanged. -/
  swap : σ → σ → σ × σ
  /-- `==`, `<`, `>`, `<=`, `>=` and `<=>` on containers
  ([container.reqmts] equality, [sequence.reqmts] ordering). -/
  eq : σ → σ → Bool
  lt : σ → σ → Bool
  gt : σ → σ → Bool
  le : σ → σ → Bool
  ge : σ → σ → Bool
  cmp : σ → σ → Ordering
  /-- `Container(first, last)`. -/
  consIter : List α → σ
  /-- `ranges::to<Container>(rg)`. -/
  consRange : List α → σ
  /-- Allocator-aware constructions ([allocator.uses.construction]). -/
  consAlloc : A → σ
  consCopyAlloc : σ → A → σ
  consMoveAlloc : σ → A → σ
  consIterAlloc : List α → A → σ
  consRangeAlloc : List α → A → σ
  /-- [container.reqmts]: `empty()` is `size() == 0`. -/
  empty_iff : ∀ c, empty c = decide (size c = 0)
  /-- The default-constructed container is empty. -/
  empty_default : empty default = true
  /-- [sequence.reqmts] `push_back`: appends one element. -/
  size_push_back : ∀ c x, size (push_back c x) = size c + 1
  size_pop_front : ∀ c, empty c = false → size (pop_front c) = size c - 1
  size_pop_back : ∀ c, empty c = false → size (pop_back c) = size c - 1
  back_push_back : ∀ c x, back (push_back c x) = some x
  front_push_back : ∀ c x, empty c = false → front (push_back c x) = front c
  front_push_default : ∀ x, front (push_back default x) = some x
  pop_front_single : ∀ x, pop_front (push_back default x) = default
  pop_back_single : ∀ x, pop_back (push_back default x) = default
  /-- [sequence.reqmts] `pop_back`: removes the last element. -/
  pop_back_push_back : ∀ c x, pop_back (push_back c x) = c
  consIter_spec : ∀ l, consIter l = l.foldl push_back default
  consRange_spec : ∀ l, consRange l = l.foldl push_back default
  /-- [sequence.reqmts] `append_range`: appends the elements in order. -/
  append_range_spec : ∀ c l, append_range c l = l.foldl push_back c
  swap_spec : ∀ c d, swap c d = (d, c)

namespace SeqContainer

variable {A α σ : Type} (C : SeqContainer A α σ)

/-- [queue.mod]/1, [stack.mod]/1: `push_range(rg)` is
`c.append_range(rg)` when that is a valid expression, and otherwise
`ranges::copy(rg, back_inserter(c))`, which appends each element. -/
def append (c : σ) (rg : List α) : σ :=
  if C.hasAppendRange then C.append_range c rg else rg.foldl C.push_back c

/-- The two branches of `append` agree: both append the elements of the
range in order. -/
theorem append_eq_fold (c : σ) (rg : List α) :
    C.append c rg = rg.foldl C.push_back c := by
  unfold append; split <;> simp [C.append_range_spec]

/-- Whether the allocator-aware constructors of the adaptor participate in
overload resolution ([queue.cons.alloc]/1, [stack.cons.alloc]/1): iff
`uses_allocator_v<container_type, Alloc>` is `true`. -/
def allocCtorsParticipate : Bool := C.usesAllocator

theorem allocCtorsParticipate_iff :
    C.allocCtorsParticipate = true ↔ C.usesAllocator = true := Iff.rfl

end SeqContainer

/-! ## A `list`-shaped container -/

section ListContainer
variable {α : Type} [DecidableEq α] [Ord α]

/-- `push_back` on a list. -/
def listPush (l : List α) (x : α) : List α := l ++ [x]

omit [DecidableEq α] [Ord α] in
theorem listPush_foldl (b : List α) (l : List α) :
    l.foldl listPush b = b ++ l := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, listPush]; rw [ih (b ++ [x])]; simp [List.append_assoc]

omit [DecidableEq α] [Ord α] in
theorem listPush_foldl_nil (l : List α) : l.foldl listPush [] = l := by
  simpa using listPush_foldl [] l

/-- `list<T>` (or `deque<T>`) as a sequence container: the state is the list
of elements, the allocator is irrelevant to the abstract state. -/
def listContainer : SeqContainer Unit α (List α) where
  usesAllocator := true
  isSwappable := true
  nothrowSwappable := true
  default := []
  empty := fun c => c.isEmpty
  size := fun c => c.length
  front := fun c => c.head?
  back := fun c => c.getLast?
  push_back := listPush
  pop_front := fun c => c.tail
  pop_back := fun c => c.take (c.length - 1)
  hasAppendRange := true
  append_range := fun c l => c ++ l
  swap := fun c d => (d, c)
  eq := fun c d => decide (c = d)
  lt := fun c d => compare c d == .lt
  gt := fun c d => compare c d == .gt
  le := fun c d => (compare c d == .eq) || (compare c d == .lt)
  ge := fun c d => (compare c d == .eq) || (compare c d == .gt)
  cmp := fun c d => compare c d
  consIter := fun l => l.foldl listPush []
  consRange := fun l => l.foldl listPush []
  consAlloc := fun _ => []
  consCopyAlloc := fun c _ => c
  consMoveAlloc := fun c _ => c
  consIterAlloc := fun l _ => l.foldl listPush []
  consRangeAlloc := fun l _ => l.foldl listPush []
  empty_iff := by
    intro c; cases c <;> simp
  empty_default := rfl
  size_push_back := by intro c x; simp [listPush, List.length_append]
  size_pop_front := by
    intro c h; cases c with
    | nil => simp at h
    | cons _ cs => simp
  size_pop_back := by
    intro c h; cases c with
    | nil => simp at h
    | cons _ cs =>
      simp only [List.length_cons, Nat.sub_succ]
      simp [List.length_take]
  back_push_back := by intro c x; simp [listPush, List.getLast?_append]
  front_push_back := by
    intro c x h; cases c with
    | nil => simp at h
    | cons y cs => simp [listPush]
  front_push_default := by intro x; simp [listPush]
  pop_front_single := by intro x; simp [listPush]
  pop_back_single := by intro x; simp [listPush]
  pop_back_push_back := by
    intro c x; simp [listPush]
  consIter_spec := by intro l; rw [listPush_foldl [] l]
  consRange_spec := by intro l; rw [listPush_foldl [] l]
  append_range_spec := by intro c l; exact (listPush_foldl c l).symm
  swap_spec := by intro c d; rfl

@[simp] theorem listContainer_default : (listContainer (α := α)).default = [] := rfl
@[simp] theorem listContainer_push (c : List α) (x : α) :
    (listContainer (α := α)).push_back c x = c ++ [x] := rfl
@[simp] theorem listContainer_size (c : List α) : (listContainer (α := α)).size c = c.length := rfl
@[simp] theorem listContainer_pop_front (c : List α) :
    (listContainer (α := α)).pop_front c = c.tail := rfl
@[simp] theorem listContainer_pop_back (c : List α) :
    (listContainer (α := α)).pop_back c = c.take (c.length - 1) := rfl
@[simp] theorem listContainer_front (c : List α) : (listContainer (α := α)).front c = c.head? := rfl
@[simp] theorem listContainer_back (c : List α) : (listContainer (α := α)).back c = c.getLast? := rfl
@[simp] theorem listContainer_empty (c : List α) :
    (listContainer (α := α)).empty c = c.isEmpty := rfl

end ListContainer

/-! ## Synopses as data -/

/-- Kind of a declaration as written in a synopsis. -/
inductive DeclKind where
  /-- `using` alias. -/
  | alias
  /-- Constructor or deduction guide. -/
  | ctor
  /-- Member function. -/
  | member
  /-- Non-member (friend or namespace-scope) function. -/
  | nonmember
  /-- Partial specialization such as `uses_allocator<...>`. -/
  | partialSpec
  /-- Exposition-only tag type. -/
  | tag
  /-- Nested class. -/
  | nestedClass
  /-- Data member. -/
  | dataMember
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of a synopsis. `params` is the parameter list as
written; an empty list is `()`. -/
structure MemberDecl where
  kind : DeclKind
  /-- Spelling, e.g. `operator==`. -/
  name : String
  isConstexpr : Bool
  isNoexcept : Bool
  /-- Trailing `const`. -/
  isConst : Bool
  /-- A function template (possibly constrained). -/
  isTemplate : Bool
  params : List String
  deriving Repr, DecidableEq, Inhabited

/-- Names declared in a synopsis. -/
def MemberDecl.names (s : List MemberDecl) : List String := s.map (·.name)

/-! ## Exceptions thrown by library functions -/

/-- The exception types the container adaptors and `flat_map` can throw. -/
inductive Exception where
  /-- `std::out_of_range` ([out.of.range]). -/
  | outOfRange
  deriving Repr, DecidableEq, BEq, Inhabited

end CppStd.Containers.Part08
