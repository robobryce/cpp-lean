import CppStd.Containers.Part08.Basic
import CppStd.Containers.Part08.Guides

/-!
# [queue] Class template `queue`

An abstract state for `queue<T, Container>`: the protected member `c`
([queue.defn]). Every member forwards to `c`; the constructors initialize
`c` with their argument.
-/

namespace CppStd.Containers.Part08

-- [queue.defn]: a `queue` is its underlying container `c`. -/
structure Queue (A α σ : Type) where
  /-- The protected `Container c`. -/
  c : σ

/-- Arguments of an allocator-aware constructor ([queue.cons.alloc]). -/
structure AllocArgs (A α σ : Type) where
  /-- The allocator `a`. -/
  a : A
  /-- A container argument (`cont`, `q.c`), if the constructor takes one. -/
  cont : Option σ
  /-- An iterator range or range argument, if the constructor takes one. -/
  items : Option (List α)
  deriving Inhabited

namespace Queue

variable {A α σ : Type} (C : SeqContainer A α σ)

/-! ### Synopsis -/

/-- The synopsis of `queue` ([queue.defn]) as data. -/
def synopsis : List MemberDecl :=
  let a (n : String) : MemberDecl := ⟨.alias, n, false, false, false, false, []⟩
  let c (t : Bool) (p : List String) : MemberDecl := ⟨.ctor, "queue", true, false, false, t, p⟩
  let g (p : List String) : MemberDecl := ⟨.ctor, "queue", false, false, false, false, p⟩
  let m (n : String) (k : Bool) (t : Bool) (p : List String) : MemberDecl :=
    ⟨.member, n, true, false, k, t, p⟩
  [a "value_type", a "reference", a "const_reference", a "size_type", a "container_type",
   ⟨.dataMember, "c", false, false, false, false, []⟩,
   c false ["()"], c false ["const Container&"], c false ["Container&&"],
   c true ["InputIterator, InputIterator"], c true ["from_range_t, R&&"],
   c true ["const Alloc&"], c true ["const Container&, const Alloc&"], c true ["Container&&, const Alloc&"],
   c true ["const queue&, const Alloc&"], c true ["queue&&, const Alloc&"],
   c true ["InputIterator, InputIterator, const Alloc&"], c true ["from_range_t, R&&, const Alloc&"],
   m "empty" true false [], m "size" true false [], m "front" false false [], m "front" true false [],
   m "back" false false [], m "back" true false [], m "push" false false ["const value_type&"],
   m "push" false false ["value_type&&"], m "push_range" false true ["R&&"],
   m "emplace" false true ["Args&&..."], m "pop" false false [], m "swap" false false ["queue&"],
   g ["Container"], g ["InputIterator, InputIterator"], g ["from_range_t, R&&"],
   g ["Container, Allocator"], g ["InputIterator, InputIterator, Allocator"], g ["from_range_t, R&&, Allocator"],
   ⟨.partialSpec, "uses_allocator", false, false, false, false, []⟩]

/-- The synopsis has one `push_range`, one `swap` member and one free `swap`
per spelling, as the draft lists them.
#guard (MemberDecl.names synopsis).count "push_range" == 1

-- The members specified in [queue.cons]–[queue.special] are declared in
the synopsis.
#guard ["push_range", "swap", "emplace", "pop", "front", "back", "empty", "size"].all
  (· ∈ MemberDecl.names synopsis)

/-! ### Definition and members ([queue.defn]) -/

-- [queue.defn] `constexpr queue() : queue(Container())`. -/
def default : Queue A α σ := ⟨C.default⟩

/-- `empty()`: `c.empty()`. -/
def empty (q : Queue A α σ) : Bool := C.empty q.c
/-- `size()`: `c.size()`. -/
def size (q : Queue A α σ) : Nat := C.size q.c
/-- `front()`: `c.front()`. -/
def front (q : Queue A α σ) : Option α := C.front q.c
/-- `back()`: `c.back()`. -/
def back (q : Queue A α σ) : Option α := C.back q.c

/-- `void push(const value_type& x)`: `c.push_back(x)`. -/
def push (q : Queue A α σ) (x : α) : Queue A α σ := ⟨C.push_back q.c x⟩

/-- `decltype(auto) emplace(Args&&... args)`: `c.emplace_back(args...)`,
which appends a value constructed from `args`; the returned reference
designates the new last element. -/
def emplace (q : Queue A α σ) (x : α) : Queue A α σ × Option α :=
  (push C q x, back C (push C q x))

/-- `void pop()`: `c.pop_front()`. -/
def pop (q : Queue A α σ) : Queue A α σ := ⟨C.pop_front q.c⟩

/-- `void swap(queue& q)`: `swap(c, q.c)`; returns the states of `*this`
and `q` after the call. -/
def swap (q r : Queue A α σ) : Queue A α σ × Queue A α σ :=
  (⟨(C.swap q.c r.c).1⟩, ⟨(C.swap q.c r.c).2⟩)

/-- [queue.defn]/1: a `queue` is a FIFO adaptor — the element pushed first is
the front and is removed by `pop`. -/
theorem front_push_default (x : α) : front C (push C (default C) x) = some x := by
  simp [front, push, default, C.front_push_default]

theorem back_push (q : Queue A α σ) (x : α) : back C (push C q x) = some x := by
  simp [back, push, C.back_push_back]

theorem front_push (q : Queue A α σ) (x : α) (h : q.empty C = false) :
    front C (push C q x) = front C q := by
  simp [front, push, C.front_push_back _ _ h]

theorem size_push (q : Queue A α σ) (x : α) : size C (push C q x) = size C q + 1 := by
  simp [size, push, C.size_push_back]

theorem size_pop (q : Queue A α σ) (h : empty C q = false) :
    size C (pop C q) = size C q - 1 := by
  simp [pop, size, C.size_pop_front _ h]

/-- `empty()` is `size() == 0`. -/
theorem empty_iff (q : Queue A α σ) : empty C q = decide (size C q = 0) := C.empty_iff q.c

theorem pop_push_default (x : α) : pop C (push C (default C) x) = default C := by
  simp [pop, push, default, C.pop_front_single]

/-- [queue.mod]/1 `push_range(R&& rg)`: `c.append_range(rg)` if valid,
otherwise `ranges::copy(rg, back_inserter(c))`. -/
def pushRange (q : Queue A α σ) (rg : List α) : Queue A α σ := ⟨C.append q.c rg⟩

/-- Folding `push` over a list is pushing each element onto `c`. -/
theorem foldl_push (q : Queue A α σ) (rg : List α) :
    rg.foldl (push C) q = ⟨rg.foldl C.push_back q.c⟩ := by
  induction rg generalizing q with
  | nil => rfl
  | cons x rg ih => simp [push, ih]

theorem size_foldl_push (q : Queue A α σ) (rg : List α) :
    size C (rg.foldl (push C) q) = size C q + rg.length := by
  induction rg generalizing q with
  | nil => simp
  | cons x rg ih => rw [List.foldl_cons, ih, size_push, List.length_cons]; omega

/-- Both forms of `push_range` append every element of `rg`, in order. -/
theorem pushRange_eq_fold (q : Queue A α σ) (rg : List α) :
    pushRange C q rg = rg.foldl (push C) q := by
  unfold pushRange push
  rw [C.append_eq_fold, ← foldl_push]
  rfl

theorem size_pushRange (q : Queue A α σ) (rg : List α) :
    size C (pushRange C q rg) = size C q + rg.length := by
  rw [pushRange_eq_fold]; exact size_foldl_push C q rg

/-! ### Constructors ([queue.cons]) -/

/-- `constexpr explicit queue(const Container& cont)`: initializes `c` with
`cont`. -/
def mkCopy (cont : σ) : Queue A α σ := ⟨cont⟩

/-- `constexpr explicit queue(Container&& cont)`: initializes `c` with
`std::move(cont)`. The moved-from container is left in a valid but
unspecified state ([defns.valid]); the model transfers its state. -/
def mkMove (cont : σ) : Queue A α σ := ⟨cont⟩

/-- `template<class InputIterator> constexpr queue(InputIterator first,
InputIterator last)`: initializes `c` with `first` as the first argument and
`last` as the second argument. -/
def mkIter (items : List α) : Queue A α σ := ⟨C.consIter items⟩

/-- `template<container-compatible-range<T> R> constexpr queue(from_range_t,
R&& rg)`: initializes `c` with `ranges::to<Container>(std::forward<R>(rg))`. -/
def mkRange (items : List α) : Queue A α σ := ⟨C.consRange items⟩

/-- The iterator and range constructors produce the queue holding the
elements of the range, in order. -/
theorem mkIter_spec (items : List α) :
    mkIter C items = items.foldl (push C) (default C) := by
  simp [mkIter, default, C.consIter_spec]
  rw [foldl_push]

theorem mkRange_spec (items : List α) :
    mkRange C items = items.foldl (push C) (default C) := by
  simp [mkRange, default, C.consRange_spec]
  rw [foldl_push]

theorem size_mkIter (items : List α) : size C (mkIter C items) = items.length := by
  rw [mkIter_spec, size_foldl_push]
  have h := C.empty_iff C.default
  rw [C.empty_default] at h
  simp at h
  simp [size, default, h]

/-! ### Constructors with allocators ([queue.cons.alloc]) -/

/-- The allocator-aware constructors of [queue.cons.alloc]. -/
inductive AllocCtor where
  /-- `explicit queue(const Alloc& a)`. -/
  | alloc
  /-- `queue(const container_type& cont, const Alloc& a)`. -/
  | copyAlloc
  /-- `queue(container_type&& cont, const Alloc& a)`. -/
  | moveAlloc
  /-- `queue(const queue& q, const Alloc& a)`. -/
  | copySelfAlloc
  /-- `queue(queue&& q, const Alloc& a)`. -/
  | moveSelfAlloc
  /-- `queue(InputIterator first, InputIterator last, const Alloc& alloc)`. -/
  | iterAlloc
  /-- `queue(from_range_t, R&& rg, const Alloc& a)`. -/
  | rangeAlloc
  deriving Repr, DecidableEq, Inhabited

/-- [queue.cons.alloc]/1: if `uses_allocator_v<container_type, Alloc>` is
`false` the constructors in this subclause shall not participate in overload
resolution. Participating is modelled by the selected constructor yielding
a queue; a non-participating one yields `none`. The effects of /2–/8
initialize `c` with the container's allocator-aware constructor
([allocator.uses.construction]). -/
def allocCtor : AllocCtor → AllocArgs A α σ → Option (Queue A α σ)
  | .alloc, args => if C.usesAllocator then some ⟨C.consAlloc args.a⟩ else none
  | .copyAlloc, args =>
      if C.usesAllocator then args.cont.map fun c => ⟨C.consCopyAlloc c args.a⟩ else none
  | .moveAlloc, args =>
      if C.usesAllocator then args.cont.map fun c => ⟨C.consMoveAlloc c args.a⟩ else none
  | .copySelfAlloc, args =>
      if C.usesAllocator then args.cont.map fun c => ⟨C.consCopyAlloc c args.a⟩ else none
  | .moveSelfAlloc, args =>
      if C.usesAllocator then args.cont.map fun c => ⟨C.consMoveAlloc c args.a⟩ else none
  | .iterAlloc, args =>
      if C.usesAllocator then args.items.map fun l => ⟨C.consIterAlloc l args.a⟩ else none
  | .rangeAlloc, args =>
      if C.usesAllocator then args.items.map fun l => ⟨C.consRangeAlloc l args.a⟩ else none

/-- If `uses_allocator_v<container_type, Alloc>` is `false`, no allocator
constructor is selected. -/
theorem allocCtor_none_of_not_uses (h : C.usesAllocator = false)
    (k : AllocCtor) (args : AllocArgs A α σ) : allocCtor C k args = none := by
  cases k <;> simp [allocCtor, h]

/-- If it is `true` and the arguments fit the constructor, the queue is
constructed. -/
theorem allocCtor_alloc (h : C.usesAllocator = true) (a : A) :
    allocCtor C .alloc ⟨a, none, none⟩ = some ⟨C.consAlloc a⟩ := by
  simp [allocCtor, h]

theorem allocCtor_copyAlloc (h : C.usesAllocator = true) (a : A) (c : σ) :
    allocCtor C .copyAlloc ⟨a, some c, none⟩ = some ⟨C.consCopyAlloc c a⟩ := by
  simp [allocCtor, h]

/-! ### Operators ([queue.ops]) -/

/-- `operator==(x, y)` returns `x.c == y.c`. -/
def opEq (x y : Queue A α σ) : Bool := C.eq x.c y.c
/-- `operator!=` returns `x.c != y.c`. -/
def opNe (x y : Queue A α σ) : Bool := !C.eq x.c y.c
/-- `operator<` returns `x.c < y.c`. -/
def opLt (x y : Queue A α σ) : Bool := C.lt x.c y.c
/-- `operator>` returns `x.c > y.c`. -/
def opGt (x y : Queue A α σ) : Bool := C.gt x.c y.c
/-- `operator<=` returns `x.c <= y.c`. -/
def opLe (x y : Queue A α σ) : Bool := C.le x.c y.c
/-- `operator>=` returns `x.c >= y.c`. -/
def opGe (x y : Queue A α σ) : Bool := C.ge x.c y.c
/-- `operator<=>` returns `x.c <=> y.c`. -/
def opCmp (x y : Queue A α σ) : Ordering := C.cmp x.c y.c

theorem opEq_refl (x : Queue A α σ) (h : ∀ c, C.eq c c = true) : opEq C x x = true := h x.c

theorem opNe_eq (x y : Queue A α σ) : opNe C x y = !opEq C x y := rfl

/-- Equality of queues is equality of their containers. -/
theorem opEq_inj (h : ∀ c d, C.eq c d = true → c = d) {x y : Queue A α σ}
    (e : opEq C x y = true) : x.c = y.c := h _ _ e

/-! ### Specialized algorithms ([queue.special]) -/

/-- `swap(x, y)`: participates iff `is_swappable_v<Container>` is `true`
(Constraints), and is `noexcept(noexcept(x.swap(y)))`. -/
def swapFree (x y : Queue A α σ) : Option (Queue A α σ × Queue A α σ) :=
  if C.isSwappable then some (swap C x y) else none

/-- The `noexcept` specification of the free `swap`. -/
def swapFreeNoexcept : Bool := C.nothrowSwappable

/-- Effects: as if by `x.swap(y)`. -/
theorem swapFree_swap (h : C.isSwappable = true) (x y : Queue A α σ) :
    swapFree C x y = some (swap C x y) := by simp [swapFree, h]

theorem swap_swap (x y : Queue A α σ) : swap C x y = (y, x) := by
  simp [swap, C.swap_spec]

theorem swapFree_none (h : C.isSwappable = false) (x y : Queue A α σ) :
    swapFree C x y = none := by simp [swapFree, h]

/-! ### Deduction guides ([queue.defn]) -/

/-- The deduction guides of `queue`. -/
def guides : List Guide :=
  [{ patterns := [Pattern.container], result := [TArgExpr.valueType 0, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator], result := [TArgExpr.iterValueType 0] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange], result := [TArgExpr.rangeValueT 1] },
   { patterns := [Pattern.container, Pattern.allocator], result := [TArgExpr.valueType 0, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.allocator],
     result := [TArgExpr.iterValueType 0, TArgExpr.app "deque" [TArgExpr.iterValueType 0, TArgExpr.allocRebind 2 (TArgExpr.iterValueType 0)]] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1, TArgExpr.app "deque" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 2 (TArgExpr.rangeValueT 1)]] }]

/-- `template<class T, class Container, class Alloc> struct
uses_allocator<queue<T, Container>, Alloc> : uses_allocator<Container, Alloc>::type`. -/
def usesAllocator : Bool := C.usesAllocator

end Queue

/-! ## Checks on a `list`-shaped container -/

section Checks
open Queue

/-- The `list`-shaped container with `Int` elements. -/
abbrev LC : SeqContainer Unit Int (List Int) := listContainer

/-- A `queue<int>`-like adaptor over `LC`. -/
abbrev Q := Queue Unit Int (List Int)

#guard (default LC).c == []
#guard (mkIter LC [1, 2, 3]).c == [1, 2, 3]
#guard front LC (mkIter LC [1, 2, 3]) == some 1
#guard back LC (mkIter LC [1, 2, 3]) == some 3
#guard (pop LC (mkIter LC [1, 2, 3])).c == [2, 3]
#guard (push LC (mkIter LC [1, 2]) 3).c == [1, 2, 3]
#guard (pushRange LC (mkIter LC [1]) [2, 3]).c == [1, 2, 3]
#guard (emplace LC (default LC) 5).2 == some 5
#guard (swap LC (mkIter LC [1]) (mkIter LC [2])).1.c == [2]
#guard (swap LC (mkIter LC [1]) (mkIter LC [2])).2.c == [1]
#guard opEq LC (mkIter LC [1, 2]) (mkIter LC [1, 2]) == true
#guard opLt LC (mkIter LC [1, 2]) (mkIter LC [1, 3]) == true
#guard opCmp LC (mkIter LC [1]) (mkIter LC [2]) == .lt
#guard (allocCtor LC .alloc ⟨(), none, none⟩).map (·.c) == some []
#guard (allocCtor LC .copyAlloc ⟨(), some [1], none⟩).map (·.c) == some [1]
#guard (allocCtor LC .iterAlloc ⟨(), none, some [1, 2]⟩).map (·.c) == some [1, 2]
#guard (allocCtor ({ LC with usesAllocator := false }) .alloc ⟨(), none, none⟩).isNone
#guard ((swapFree LC (⟨[1]⟩ : Q) ⟨[2]⟩).map fun p => (p.1.c, p.2.c)) == some ([2], [1])
#guard (swapFree ({ LC with isSwappable := false }) ⟨[1]⟩ ⟨[2]⟩).isNone

/-- The deduction guides, instantiated for `Int` elements. -/
abbrev G : List Guide := Queue.guides

-- Deduction: `queue(Container)` gives `queue<Container::value_type, Container>`.
#guard (G[0]!.deduce (testEnv [some (CppType.fundamental .int)] [] []) [CppType.class_ ⟨9⟩]) ==
  some [CppType.fundamental .int, CppType.class_ ⟨9⟩]

-- Deduction: `queue(InputIterator, InputIterator)` gives `queue<iter-value-type>`.
#guard (G[1]!.deduce (testEnv [] [some (CppType.fundamental .int), some (CppType.fundamental .int)] [])
    [CppType.fundamental .int, CppType.fundamental .int]) == some [CppType.fundamental .int]

-- Deduction: `queue(from_range_t, R&&, Allocator)` gives
-- `queue<range_value_t<R>, deque<range_value_t<R>, Allocator>>`.
#guard (G[5]!.deduce (testEnv [] [] [none, some (CppType.fundamental .int)])
    [CppType.class_ ⟨1⟩, CppType.class_ ⟨3⟩, CppType.class_ ⟨42⟩]) ==
  some [CppType.fundamental .int, CppType.class_ ⟨7⟩]

-- A container argument without `value_type` does not match the first guide.
#guard (G[0]!.deduce (testEnv [none] [] []) [CppType.class_ ⟨9⟩]) == none

end Checks

end CppStd.Containers.Part08
