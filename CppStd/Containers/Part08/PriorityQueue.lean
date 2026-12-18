import CppStd.Containers.Part08.Basic
import CppStd.Containers.Part08.Guides
import CppStd.Containers.Part08.Heap

/-!
# [priority.queue] Class template `priority_queue`

An abstract state for `priority_queue<T, Container, Compare>`: the protected
members `c` and `comp` ([priqueue.overview]). The heap algorithms of
`CppStd.Containers.Part08.Heap` model `make_heap`, `push_heap` and `pop_heap`
([alg.heap.operations]); the comparison `comp` is a parameter of every
member and is assumed to be a strict weak ordering where a heap property is
asserted.
-/

namespace CppStd.Containers.Part08

open scoped List
open List (Perm)

/-- [priqueue.overview]: a `priority_queue` is its underlying container `c`;
the comparison object `comp` is supplied with every operation below. -/
structure PriorityQueue (α : Type) where
  /-- The protected `Container c`. -/
  c : List α
  deriving Repr, Inhabited

/-- Arguments of an allocator-aware constructor ([priqueue.cons.alloc]). -/
structure PQAllocArgs (A α : Type) where
  /-- The allocator `a`. -/
  a : A
  /-- A comparison argument, if the constructor takes one. -/
  comp : Option (α → α → Bool)
  /-- A container argument (`cont`, `q.c`), if the constructor takes one. -/
  cont : Option (List α)
  /-- An iterator range or range argument, if the constructor takes one. -/
  items : Option (List α)
  deriving Inhabited

namespace PriorityQueue

variable {A α : Type}

/-! ### Synopsis ([priqueue.overview]) -/

/-- The synopsis of `priority_queue` as data. -/
def synopsis : List MemberDecl :=
  let a (n : String) : MemberDecl := ⟨.alias, n, false, false, false, false, []⟩
  let c (t : Bool) (p : List String) : MemberDecl := ⟨.ctor, "priority_queue", true, false, false, t, p⟩
  let m (n : String) (k : Bool) (t : Bool) (p : List String) : MemberDecl :=
    ⟨.member, n, true, false, k, t, p⟩
  [a "value_type", a "reference", a "const_reference", a "size_type", a "container_type",
   a "value_compare",
   ⟨.dataMember, "c", false, false, false, false, []⟩,
   ⟨.dataMember, "comp", false, false, false, false, []⟩,
   c false ["Compare"], c false ["Compare, Container"],
   c true ["InputIterator, InputIterator, Compare"], c true ["InputIterator, InputIterator, Compare, Container&"],
   c true ["InputIterator, InputIterator, Compare, Container&&"],
   c true ["from_range_t, R&&, Compare"],
   c true ["Alloc"], c true ["Compare, Alloc"], c true ["Compare, Container&, Alloc"],
   c true ["Compare, Container&&, Alloc"], c true ["priority_queue&, Alloc"],
   c true ["priority_queue&&, Alloc"], c true ["InputIterator, InputIterator, Alloc"],
   c true ["InputIterator, InputIterator, Compare, Alloc"],
   c true ["InputIterator, InputIterator, Compare, Container&, Alloc"],
   c true ["InputIterator, InputIterator, Compare, Container&&, Alloc"],
   c true ["from_range_t, R&&, Compare, Alloc"], c true ["from_range_t, R&&, Alloc"],
   m "empty" true false [], m "size" true false [], m "top" true false [],
   m "push" false false ["const value_type&"], m "push" false false ["value_type&&"],
   m "push_range" false true ["R&&"], m "emplace" false true ["Args&&..."],
   m "pop" false false [], m "swap" false false ["priority_queue&"]]

/-- `constexpr priority_queue() : priority_queue(Compare())` and
`constexpr explicit priority_queue(const Compare& x) : priority_queue(x, Container())`:
an empty heap. -/
def default : PriorityQueue α := ⟨[]⟩

/-! ### Members ([priqueue.members]) -/

/-- `empty()`: `c.empty()`. -/
def empty (q : PriorityQueue α) : Bool := q.c.isEmpty
/-- `size()`: `c.size()`. -/
def size (q : PriorityQueue α) : Nat := q.c.length
/-- `const_reference top()`: `c.front()`. -/
def top (q : PriorityQueue α) : Option α := q.c[0]?

/-- `void push(const value_type& x)`: as if by `c.push_back(x); push_heap(...)`. -/
def push (comp : α → α → Bool) (q : PriorityQueue α) (x : α) : PriorityQueue α :=
  ⟨pushHeap comp (q.c ++ [x])⟩

/-- [priqueue.members]/2 `push(value_type&& x)`: as if by
`c.push_back(std::move(x)); push_heap(...)` — the same state transition. -/
def pushMove (comp : α → α → Bool) (q : PriorityQueue α) (x : α) : PriorityQueue α :=
  push comp q x

/-- `void emplace(Args&&... args)`: as if by `c.emplace_back(args...); push_heap(...)`. -/
def emplace (comp : α → α → Bool) (q : PriorityQueue α) (x : α) : PriorityQueue α :=
  push comp q x

/-- [priqueue.members]/3 `push_range(R&& rg)`: appends `rg` to `c`, then restores
the heap property as if by `make_heap`. -/
def pushRange (comp : α → α → Bool) (q : PriorityQueue α) (rg : List α) : PriorityQueue α :=
  ⟨makeHeap comp (q.c ++ rg)⟩

/-- `void pop()`: as if by `pop_heap(...); c.pop_back()`. -/
def pop (comp : α → α → Bool) (q : PriorityQueue α) : PriorityQueue α :=
  ⟨popHeap comp q.c⟩

/-- `void swap(priority_queue& q) noexcept(...)`: exchanges `c` and `comp`; returns
the states of `*this` and `q` after the call. -/
def swap (q r : PriorityQueue α) : PriorityQueue α × PriorityQueue α := (r, q)

/-! ### Heap invariants of the members -/

variable {comp : α → α → Bool}

/-- `push` turns a heap into a heap. -/
theorem push_isHeap (H : StrictWeakOrder comp) {q : PriorityQueue α} (h : IsHeap comp q.c) :
    IsHeap comp (push comp q x).c := pushHeap_isHeap H h

theorem pushMove_isHeap (H : StrictWeakOrder comp) {q : PriorityQueue α} (h : IsHeap comp q.c) :
    IsHeap comp (pushMove comp q x).c := push_isHeap H h

theorem emplace_isHeap (H : StrictWeakOrder comp) {q : PriorityQueue α} (h : IsHeap comp q.c) :
    IsHeap comp (emplace comp q x).c := push_isHeap H h

/-- [priqueue.members]/3 Ensures: `is_heap(c.begin(), c.end(), comp)` is `true`. -/
theorem pushRange_isHeap (H : StrictWeakOrder comp) (q : PriorityQueue α) (rg : List α) :
    IsHeap comp (pushRange comp q rg).c := makeHeap_isHeap H _

/-- `push_range` keeps the elements of `c` and adds those of `rg`. -/
theorem pushRange_perm [DecidableEq α] (q : PriorityQueue α) (rg : List α) :
    (pushRange comp q rg).c ~ q.c ++ rg := makeHeap_perm comp _

/-- `pop` turns a nonempty heap into a heap. -/
theorem pop_isHeap (H : StrictWeakOrder comp) (q : PriorityQueue α) : IsHeap comp (pop comp q).c := popHeap_isHeap H _

/-- `pop` removes exactly one element: the remaining elements are those of `c`
other than its first. -/
theorem pop_perm [DecidableEq α] (q : PriorityQueue α) : (pop comp q).c ~ q.c.tail := popHeap_perm comp _

theorem size_push [DecidableEq α] (q : PriorityQueue α) (x : α) :
    size (push comp q x) = size q + 1 := by
  simp only [size, push, pushHeap_length, List.length_append, List.length_singleton]

theorem size_pushRange [DecidableEq α] (q : PriorityQueue α) (rg : List α) :
    size (pushRange comp q rg) = size q + rg.length := by
  simp only [size, pushRange, ← List.length_append]
  exact makeHeap_length comp _

theorem size_pop [DecidableEq α] (q : PriorityQueue α) :
    size (pop comp q) = size q - 1 := by
  simp only [size, pop, popHeap, makeHeap_length, List.length_tail]

/-- `empty()` is `size() == 0`. -/
theorem empty_iff [DecidableEq α] (q : PriorityQueue α) : q.empty = decide (q.size = 0) := by
  simp only [empty, size]
  rcases q with ⟨l⟩
  cases l with
  | nil => rfl
  | cons _ _ => rfl

/-- `top()` is the element at the front of the heap, and the heap property makes it
maximal: no element of `c` is greater than `top()`. -/
theorem top_max (H : StrictWeakOrder comp) (q : PriorityQueue α) (h : IsHeap comp q.c)
    {j : Nat} (hj0 : 0 < j) (hj : j < q.c.length) : ltAt comp q.c 0 j = false :=
  IsHeap_top_max H h j hj0 hj (Nat.lt_trans hj0 hj)

/-- In terms of `top()`: no element of a nonempty heap compares greater than
the element returned by `top()`. -/
theorem top_max' (H : StrictWeakOrder comp) (q : PriorityQueue α) (h : IsHeap comp q.c)
    {x : α} (htx : q.top = some x) {j : Nat} (hj0 : 0 < j) (hj : j < q.c.length) :
    comp x q.c[j] = false := by
  obtain ⟨h0, hx0⟩ := List.getElem?_eq_some_iff.mp htx
  rw [show x = q.c[0] from hx0.symm]
  rw [← @ltAt_of_lt α comp q.c 0 j h0 hj]
  exact top_max H q h hj0 hj

/-- `top()` is unchanged by `push` when the new element does not compare greater. -/
theorem top_push_default (x : α) : top (push comp (default : PriorityQueue α) x) = some x := by
  simp [top, push, default, pushHeap, siftUp, siftUpFuel]

/-- The default queue is empty and a heap. -/
theorem default_empty : (default : PriorityQueue α).empty = true := rfl

theorem default_isHeap : IsHeap comp (default : PriorityQueue α).c := by
  intro j _ hj; simp [default] at hj

/-! ### Constructors ([priqueue.cons]) -/

/-- [priqueue.cons]/1 `constexpr priority_queue(const Compare& x, const Container& y)`:
initializes `comp` with `x` and `c` with `y`; calls `make_heap`. -/
def mkCopy (comp : α → α → Bool) (y : List α) : PriorityQueue α := ⟨makeHeap comp y⟩

/-- [priqueue.cons]/2 `constexpr priority_queue(const Compare& x, Container&& y)`. -/
def mkMove (comp : α → α → Bool) (y : List α) : PriorityQueue α := ⟨makeHeap comp y⟩

/-- [priqueue.cons]/3 `priority_queue(InputIterator first, InputIterator last, const Compare& x)`. -/
def mkIter (comp : α → α → Bool) (items : List α) : PriorityQueue α := ⟨makeHeap comp items⟩

/-- [priqueue.cons]/4 `priority_queue(first, last, x, const Container& y)` and
[5] `(first, last, x, Container&& y)`: `c.insert(c.end(), first, last)` then `make_heap`. -/
def mkIterCont (comp : α → α → Bool) (y items : List α) : PriorityQueue α :=
  ⟨makeHeap comp (y ++ items)⟩

/-- [priqueue.cons]/6 `priority_queue(from_range_t, R&& rg, const Compare& x)`. -/
def mkRange (comp : α → α → Bool) (items : List α) : PriorityQueue α := ⟨makeHeap comp items⟩

/-- Every constructor leaves `c` a heap. -/
theorem mkCopy_isHeap (comp : α → α → Bool) (H : StrictWeakOrder comp) (y : List α) :
    IsHeap comp (mkCopy comp y).c := makeHeap_isHeap H _

theorem mkMove_isHeap (comp : α → α → Bool) (H : StrictWeakOrder comp) (y : List α) :
    IsHeap comp (mkMove comp y).c := makeHeap_isHeap H _

theorem mkIter_isHeap (comp : α → α → Bool) (H : StrictWeakOrder comp) (items : List α) :
    IsHeap comp (mkIter comp items).c := makeHeap_isHeap H _

theorem mkIterCont_isHeap [DecidableEq α] (comp : α → α → Bool) (H : StrictWeakOrder comp)
    (y items : List α) : IsHeap comp (mkIterCont comp y items).c := makeHeap_isHeap H _

theorem mkRange_isHeap (comp : α → α → Bool) (H : StrictWeakOrder comp) (items : List α) :
    IsHeap comp (mkRange comp items).c := makeHeap_isHeap H _

/-- Every constructor only rearranges the elements it is given. -/
theorem mkCopy_perm [DecidableEq α] (comp : α → α → Bool) (y : List α) :
    (mkCopy comp y).c ~ y := makeHeap_perm comp _
theorem mkMove_perm [DecidableEq α] (comp : α → α → Bool) (y : List α) :
    (mkMove comp y).c ~ y := makeHeap_perm comp _
theorem mkIter_perm [DecidableEq α] (comp : α → α → Bool) (items : List α) :
    (mkIter comp items).c ~ items := makeHeap_perm comp _
theorem mkIterCont_perm [DecidableEq α] (comp : α → α → Bool) (y items : List α) :
    (mkIterCont comp y items).c ~ y ++ items := makeHeap_perm comp _
theorem mkRange_perm [DecidableEq α] (comp : α → α → Bool) (items : List α) :
    (mkRange comp items).c ~ items := makeHeap_perm comp _

theorem size_mkIter [DecidableEq α] (comp : α → α → Bool) (items : List α) :
    size (mkIter comp items) = items.length := makeHeap_length comp _

/-! ### Constructors with allocators ([priqueue.cons.alloc]) -/

/-- The allocator-aware constructors of [priqueue.cons.alloc]. -/
inductive AllocCtor where
  /-- `explicit priority_queue(const Alloc& a)`. -/
  | alloc
  /-- `priority_queue(const Compare& compare, const Alloc& a)`. -/
  | compareAlloc
  /-- `priority_queue(const Compare& compare, const Container& cont, const Alloc& a)`. -/
  | copyAlloc
  /-- `priority_queue(const Compare& compare, Container&& cont, const Alloc& a)`. -/
  | moveAlloc
  /-- `priority_queue(const priority_queue& q, const Alloc& a)`. -/
  | copySelfAlloc
  /-- `priority_queue(priority_queue&& q, const Alloc& a)`. -/
  | moveSelfAlloc
  /-- `priority_queue(InputIterator first, InputIterator last, const Alloc& a)`. -/
  | iterAlloc
  /-- `priority_queue(InputIterator first, InputIterator last, const Compare& compare, const Alloc& a)`. -/
  | iterCompareAlloc
  /-- `priority_queue(first, last, compare, const Container& cont, const Alloc& a)`. -/
  | iterCompareCopyAlloc
  /-- `priority_queue(first, last, compare, Container&& cont, const Alloc& a)`. -/
  | iterCompareMoveAlloc
  /-- `priority_queue(from_range_t, R&& rg, const Compare& compare, const Alloc& a)`. -/
  | rangeCompareAlloc
  /-- `priority_queue(from_range_t, R&& rg, const Alloc& a)`. -/
  | rangeAlloc
  deriving Repr, DecidableEq, Inhabited

/-- [priqueue.cons.alloc]/1: if `uses_allocator_v<container_type, Alloc>` is
`false` the constructors in this subclause shall not participate in overload
resolution. Participating is modelled by the selected constructor yielding
a queue; a non-participating one yields `none`. The effects of /2–/13
initialize `c` from the given container or range and call `make_heap`. -/
def allocCtor (ua : Bool) (less : α → α → Bool) : AllocCtor → PQAllocArgs A α →
    Option (PriorityQueue α)
  | .alloc, _ => if ua then some (default : PriorityQueue α) else none
  | .compareAlloc, _ => if ua then some (default : PriorityQueue α) else none
  | .copyAlloc, args =>
      if ua then args.comp.map fun comp => (args.cont.map fun y => mkCopy comp y).getD default
      else none
  | .moveAlloc, args =>
      if ua then args.comp.map fun comp => (args.cont.map fun y => mkMove comp y).getD default
      else none
  | .copySelfAlloc, args =>
      if ua then args.comp.map fun comp => (args.cont.map fun y => mkCopy comp y).getD default
      else none
  | .moveSelfAlloc, args =>
      if ua then args.comp.map fun comp => (args.cont.map fun y => mkMove comp y).getD default
      else none
  | .iterAlloc, args =>
      if ua then some (mkIter less (args.items.getD [])) else none
  | .iterCompareAlloc, args =>
      if ua then args.comp.map fun comp => mkIter comp (args.items.getD []) else none
  | .iterCompareCopyAlloc, args =>
      if ua then args.comp.map fun comp =>
        (args.cont.map fun y => mkIterCont comp y (args.items.getD [])).getD default
      else none
  | .iterCompareMoveAlloc, args =>
      if ua then args.comp.map fun comp =>
        (args.cont.map fun y => mkIterCont comp y (args.items.getD [])).getD default
      else none
  | .rangeCompareAlloc, args =>
      if ua then args.comp.map fun comp => mkRange comp (args.items.getD []) else none
  | .rangeAlloc, args =>
      if ua then some (mkRange less (args.items.getD [])) else none

/-- If `uses_allocator_v<container_type, Alloc>` is `false`, no allocator
constructor is selected. -/
theorem allocCtor_none_of_not_uses (h : ua = false) (k : AllocCtor) (args : PQAllocArgs A α) :
    allocCtor ua less k args = none := by
  cases k <;> simp [allocCtor, h]

/-- If it is `true`, `priority_queue(first, last, alloc)` constructs a heap of
the range elements compared with the default comparison. -/
theorem allocCtor_iterAlloc (h : ua = true) (a : A) (items : List α) :
    allocCtor ua less .iterAlloc ⟨a, none, none, some items⟩ =
      some (mkIter less items) := by
  simp [allocCtor, h]

theorem allocCtor_copyAlloc (h : ua = true) (a : A) (comp : α → α → Bool) (y : List α) :
    allocCtor ua less .copyAlloc ⟨a, some comp, some y, none⟩ = some (mkCopy comp y) := by
  simp [allocCtor, h]

/-! ### Specialized algorithms ([priqueue.special]) -/

/-- `swap(x, y)`: participates iff `is_swappable_v<Container>` and
`is_swappable_v<Compare>` are both `true` (Constraints), and is
`noexcept(noexcept(x.swap(y)))`. -/
def swapFree (swappableContainer swappableCompare : Bool) (x y : PriorityQueue α) :
    Option (PriorityQueue α × PriorityQueue α) :=
  if swappableContainer && swappableCompare then some (swap x y) else none

theorem swapFree_swap (hc : swappableContainer = true) (hm : swappableCompare = true)
    (x y : PriorityQueue α) : swapFree swappableContainer swappableCompare x y = some (swap x y) := by
  simp [swapFree, hc, hm]

theorem swapFree_none (hc : swappableContainer = false) (x y : PriorityQueue α) :
    swapFree swappableContainer swappableCompare x y = none := by simp [swapFree, hc]

theorem swap_swap (x y : PriorityQueue α) : swap x y = (y, x) := rfl

/-- The `noexcept` specification of the free `swap` and of the member `swap`:
`is_nothrow_swappable_v<Container> && is_nothrow_swappable_v<Compare>`. -/
def swapNoexcept (nothrowContainer nothrowCompare : Bool) : Bool :=
  nothrowContainer && nothrowCompare

/-! ### Deduction guides and `uses_allocator` ([priqueue.overview]) -/

/-- The deduction guides of `priority_queue`. -/
def guides : List Guide :=
  [{ patterns := [Pattern.any, Pattern.container],
     result := [TArgExpr.valueType 1, TArgExpr.arg 1, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.any],
     result := [TArgExpr.iterValueType 0, TArgExpr.app "vector" [TArgExpr.iterValueType 0],
       TArgExpr.arg 2] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.any],
     result := [TArgExpr.rangeValueT 1, TArgExpr.app "vector" [TArgExpr.rangeValueT 1],
       TArgExpr.arg 2] },
   { patterns := [Pattern.any, Pattern.container, Pattern.allocator],
     result := [TArgExpr.valueType 1, TArgExpr.arg 1, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.allocator],
     result := [TArgExpr.iterValueType 0,
       TArgExpr.app "vector" [TArgExpr.iterValueType 0, TArgExpr.allocRebind 2 (TArgExpr.iterValueType 0)]] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.any, Pattern.allocator],
     result := [TArgExpr.iterValueType 0,
       TArgExpr.app "vector" [TArgExpr.iterValueType 0, TArgExpr.allocRebind 3 (TArgExpr.iterValueType 0)],
       TArgExpr.arg 2] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.any, Pattern.container,
       Pattern.allocator],
     result := [TArgExpr.valueType 3, TArgExpr.arg 3, TArgExpr.arg 2] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.any, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1,
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 3 (TArgExpr.rangeValueT 1)],
       TArgExpr.arg 2] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1,
       TArgExpr.app "vector" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 2 (TArgExpr.rangeValueT 1)]] }]

/-- `template<class T, class Container, class Compare, class Alloc> struct
uses_allocator<priority_queue<T, Container, Compare>, Alloc> : uses_allocator<Container, Alloc>::type`. -/
def usesAllocator (containerUsesAllocator : Bool) : Bool := containerUsesAllocator

/-- [priqueue.overview]: "no equality is provided" for `priority_queue`. -/
def providesEquality : Bool := false

end PriorityQueue

/-! ## Checks -/

section Checks
open PriorityQueue

/-- `less<int>`. -/
abbrev ltI : Int → Int → Bool := ltInt

#guard (mkIter ltI [1, 2, 3]).c[0]! == 3
#guard (mkIter ltI [1, 2, 3]).size == 3
#guard (mkIter ltI []).empty
#guard (push ltI (mkIter ltI [1, 3]) 5).c[0]! == 5
#guard (push ltI (mkIter ltI [1, 3]) 0).size == 3
#guard (top (push ltI (mkIter ltI []) 7)) == some 7
#guard (emplace ltI (mkIter ltI [4]) 9).c[0]! == 9
#guard (pop ltI (mkIter ltI [1, 2, 3, 4, 5])).c.length == 4
#guard (pop ltI (mkIter ltI [1, 2, 3, 4, 5])).c[0]! == 4
#guard (pushRange ltI (mkIter ltI [1]) [5, 2]).c.length == 3
#guard (pushRange ltI (mkIter ltI [1]) [5, 2]).c[0]! == 5
#guard (swap (mkIter ltI [1]) (mkIter ltI [2])).1.c == [2]
#guard (allocCtor true ltI .iterAlloc ⟨(), none, none, some [1, 3]⟩).map (·.c[0]!) == some 3
#guard (allocCtor true ltI .copyAlloc ⟨(), some ltI, some [1, 3], none⟩).map (·.c[0]!) == some 3
#guard (allocCtor false ltI .alloc ⟨(), none, none, none⟩).isNone
#guard (swapFree true true ⟨[1]⟩ ⟨[2]⟩).map (·.1.c) == some [2]
#guard (swapFree true false ⟨[1]⟩ ⟨[2]⟩).isNone
#guard providesEquality == false
#guard usesAllocator true == true

/-- The deduction guides, instantiated for `Int` elements. -/
abbrev PG : List Guide := PriorityQueue.guides

-- Deduction: `priority_queue(Compare, Container)` gives
-- `priority_queue<Container::value_type, Container, Compare>`.
#guard (PG[0]!.deduce (testEnv [none, some (CppType.fundamental .int)] [] []) [CppType.class_ ⟨5⟩, CppType.class_ ⟨9⟩]) ==
  some [CppType.fundamental .int, CppType.class_ ⟨9⟩, CppType.class_ ⟨5⟩]

-- Deduction: `priority_queue(InputIterator, InputIterator, Allocator)` gives
-- `priority_queue<iter-value-type, vector<iter-value-type, Allocator>>`.
#guard (PG[4]!.deduce (testEnv [] [some (CppType.fundamental .int), some (CppType.fundamental .int)]
    [some (CppType.class_ ⟨42⟩)]) [CppType.fundamental .int, CppType.fundamental .int, CppType.class_ ⟨42⟩]) ==
    some [CppType.fundamental .int, CppType.class_ ⟨8⟩]

end Checks

end CppStd.Containers.Part08
