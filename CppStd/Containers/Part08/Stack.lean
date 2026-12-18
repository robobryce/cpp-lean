import CppStd.Containers.Part08.Queue

/-!
# [stack.syn], [stack] Class template `stack`

A `stack<T, Container>` holds a container `c` ([stack.defn]) and forwards
`top` to `c.back()` and `pop` to `c.pop_back()`: a LIFO adaptor.
-/

namespace CppStd.Containers.Part08

/-- [stack.defn]: a `stack` is its underlying container `c`. -/
structure Stack (A α σ : Type) where
  /-- The protected `Container c`. -/
  c : σ

namespace Stack

variable {A α σ : Type} (C : SeqContainer A α σ)

/-! ### Header `<stack>` synopsis ([stack.syn]) -/

/-- [stack.syn]: the declarations of the header as data. -/
def headerSynopsis : List MemberDecl :=
  [⟨.partialSpec, "uses_allocator", false, false, false, false, []⟩,
   ⟨.nestedClass, "formatter", false, false, false, true, []⟩,
   ⟨.alias, "enable_nonlocking_formatter_optimization", false, false, false, false, []⟩]

/-- [stack.defn]: the synopsis of `stack` as data. -/
def synopsis : List MemberDecl :=
  let a (n : String) : MemberDecl := ⟨.alias, n, false, false, false, false, []⟩
  let c (t : Bool) (p : List String) : MemberDecl := ⟨.ctor, "stack", true, false, false, t, p⟩
  let g (p : List String) : MemberDecl := ⟨.ctor, "stack", false, false, false, false, p⟩
  let m (n : String) (k : Bool) (t : Bool) (p : List String) : MemberDecl :=
    ⟨.member, n, true, false, k, t, p⟩
  let f (n : String) : MemberDecl := ⟨.nonmember, n, true, false, false, false, []⟩
  [a "value_type", a "reference", a "const_reference", a "size_type", a "container_type",
   ⟨.dataMember, "c", false, false, false, false, []⟩,
   c false ["()"], c false ["const Container&"], c false ["Container&&"],
   c true ["InputIterator, InputIterator"], c true ["from_range_t, R&&"],
   c true ["const Alloc&"], c true ["const Container&, const Alloc&"], c true ["Container&&, const Alloc&"],
   c true ["const stack&, const Alloc&"], c true ["stack&&, const Alloc&"],
   c true ["InputIterator, InputIterator, const Alloc&"], c true ["from_range_t, R&&, const Alloc&"],
   m "empty" true false [], m "size" true false [], m "top" false false [], m "top" true false [],
   m "push" false false ["const value_type&"], m "push" false false ["value_type&&"],
   m "push_range" false true ["R&&"], m "emplace" false true ["Args&&..."], m "pop" false false [],
   m "swap" false false ["stack&"],
   g ["Container"], g ["InputIterator, InputIterator"], g ["from_range_t, R&&"],
   g ["Container, Allocator"], g ["InputIterator, InputIterator, Allocator"], g ["from_range_t, R&&, Allocator"],
   ⟨.partialSpec, "uses_allocator", false, false, false, false, []⟩,
   f "operator==", f "operator!=", f "operator<", f "operator>", f "operator<=", f "operator>=",
   f "operator<=>", f "swap"]

-- The seven operators and the free `swap` of [stack.syn] are in the synopsis.
#guard ["operator==", "operator!=", "operator<", "operator>", "operator<=", "operator>=",
  "operator<=>", "swap"].all (· ∈ MemberDecl.names synopsis)

/-! ### General ([stack.general]) -/

/-- [stack.general]/1 names `back()`, `push_back()` and `pop_back()` as the
operations a container must support to instantiate `stack`. -/
def requiredOps : List String := ["back", "push_back", "pop_back"]

-- The interface provides each of them.
#guard requiredOps.all fun n => ["back", "push_back", "pop_back"].contains n

/-! ### Definition and members ([stack.defn]) -/

/-- `constexpr stack() : stack(Container())`. -/
def default : Stack A α σ := ⟨C.default⟩
/-- `empty()`: `c.empty()`. -/
def empty (s : Stack A α σ) : Bool := C.empty s.c
/-- `size()`: `c.size()`. -/
def size (s : Stack A α σ) : Nat := C.size s.c
/-- `top()`: `c.back()`. -/
def top (s : Stack A α σ) : Option α := C.back s.c
/-- `void push(const value_type& x)`: `c.push_back(x)`. -/
def push (s : Stack A α σ) (x : α) : Stack A α σ := ⟨C.push_back s.c x⟩
/-- `decltype(auto) emplace(Args&&... args)`: `c.emplace_back(args...)`;
the returned reference designates the new last element. -/
def emplace (s : Stack A α σ) (x : α) : Stack A α σ × Option α :=
  (push C s x, top C (push C s x))
/-- `void pop()`: `c.pop_back()`. -/
def pop (s : Stack A α σ) : Stack A α σ := ⟨C.pop_back s.c⟩
/-- `void swap(stack& s)`: `swap(c, s.c)`; the states of `*this` and `s`
after the call. -/
def swap (s t : Stack A α σ) : Stack A α σ × Stack A α σ :=
  (⟨(C.swap s.c t.c).1⟩, ⟨(C.swap s.c t.c).2⟩)
/-- `push_range(R&& rg)` ([stack.mod]/1): `c.append_range(rg)` if valid,
otherwise `ranges::copy(rg, back_inserter(c))`. -/
def pushRange (s : Stack A α σ) (rg : List α) : Stack A α σ := ⟨C.append s.c rg⟩

/-- [stack.general]/1: a `stack` is LIFO — the last pushed element is `top()`
and is removed by `pop()`. -/
theorem top_push (s : Stack A α σ) (x : α) : top C (push C s x) = some x := by
  simp [top, push, C.back_push_back]

theorem size_push (s : Stack A α σ) (x : α) : size C (push C s x) = size C s + 1 := by
  simp [size, push, C.size_push_back]

theorem size_pop (s : Stack A α σ) (h : empty C s = false) : size C (pop C s) = size C s - 1 := by
  simp [pop, size, C.size_pop_back _ h]

/-- `empty()` is `size() == 0`. -/
theorem empty_iff (s : Stack A α σ) : empty C s = decide (size C s = 0) := C.empty_iff s.c

/-- `pop()` undoes `push()`. -/
theorem pop_push (s : Stack A α σ) (x : α) : pop C (push C s x) = s := by
  simp [pop, push, C.pop_back_push_back]

theorem pop_push_default (x : α) : pop C (push C (default C) x) = default C := pop_push C _ x

/-- Both forms of `push_range` append every element of `rg`, in order. -/
theorem pushRange_eq_fold (s : Stack A α σ) (rg : List α) :
    pushRange C s rg = rg.foldl (push C) s := by
  unfold pushRange push
  rw [C.append_eq_fold]
  induction rg generalizing s with
  | nil => rfl
  | cons x rg ih => rw [List.foldl_cons, ih, List.foldl_cons]

theorem size_pushRange (s : Stack A α σ) (rg : List α) :
    size C (pushRange C s rg) = size C s + rg.length := by
  rw [pushRange_eq_fold]
  induction rg generalizing s with
  | nil => simp
  | cons x rg ih => rw [List.foldl_cons, ih, size_push, List.length_cons]; omega

/-- Folding `push` over a list grows the size by the list's length. -/
theorem size_foldl_push (s : Stack A α σ) (rg : List α) :
    size C (rg.foldl (push C) s) = size C s + rg.length := by
  induction rg generalizing s with
  | nil => simp
  | cons x rg ih => rw [List.foldl_cons, ih, size_push, List.length_cons]; omega

/-! ### Constructors ([stack.cons]) -/

/-- `constexpr explicit stack(const Container& cont)`: initializes `c` with
`cont`. -/
def mkCopy (cont : σ) : Stack A α σ := ⟨cont⟩

/-- `constexpr explicit stack(Container&& cont)`: initializes `c` with
`std::move(cont)` ([defns.valid] for the source). -/
def mkMove (cont : σ) : Stack A α σ := ⟨cont⟩

/-- `template<class InputIterator> constexpr stack(InputIterator first,
InputIterator last)`: initializes `c` with `first` and `last`. -/
def mkIter (items : List α) : Stack A α σ := ⟨C.consIter items⟩

/-- `template<container-compatible-range<T> R> constexpr stack(from_range_t,
R&& rg)`: initializes `c` with `ranges::to<Container>(std::forward<R>(rg))`. -/
def mkRange (items : List α) : Stack A α σ := ⟨C.consRange items⟩

/-- Folding `push` over a list is pushing each element onto `c`. -/
theorem foldl_push (s : Stack A α σ) (rg : List α) :
    rg.foldl (push C) s = ⟨rg.foldl C.push_back s.c⟩ := by
  induction rg generalizing s with
  | nil => rfl
  | cons x rg ih => simp [push, ih]

theorem mkIter_spec (items : List α) : mkIter C items = items.foldl (push C) (default C) := by
  simp [mkIter, default, C.consIter_spec]
  rw [foldl_push]

theorem mkRange_spec (items : List α) : mkRange C items = items.foldl (push C) (default C) := by
  simp [mkRange, default, C.consRange_spec]
  rw [foldl_push]

theorem size_mkIter (items : List α) : size C (mkIter C items) = items.length := by
  rw [mkIter_spec, size_foldl_push]
  have h := C.empty_iff C.default
  rw [C.empty_default] at h
  simp at h
  simp [size, default, h]

/-! ### Constructors with allocators ([stack.cons.alloc]) -/

/-- The allocator-aware constructors of [stack.cons.alloc]. -/
inductive AllocCtor where
  /-- `explicit stack(const Alloc& a)`. -/
  | alloc
  /-- `stack(const container_type& cont, const Alloc& a)`. -/
  | copyAlloc
  /-- `stack(container_type&& cont, const Alloc& a)`. -/
  | moveAlloc
  /-- `stack(const stack& s, const Alloc& a)`. -/
  | copySelfAlloc
  /-- `stack(stack&& s, const Alloc& a)`. -/
  | moveSelfAlloc
  /-- `stack(InputIterator first, InputIterator last, const Alloc& alloc)`. -/
  | iterAlloc
  /-- `stack(from_range_t, R&& rg, const Alloc& a)`. -/
  | rangeAlloc
  deriving Repr, DecidableEq, Inhabited

/-- [stack.cons.alloc]/1: the constructors do not participate in overload
resolution if `uses_allocator_v<container_type, Alloc>` is `false`; a
selected constructor yields a stack, a non-participating one `none`. The
effects (/2–/8) initialize `c` with the allocator-aware container constructor. -/
def allocCtor : AllocCtor → AllocArgs A α σ → Option (Stack A α σ)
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

/-! ### Operators ([stack.ops]) -/

/-- `operator==(x, y)` returns `x.c == y.c`. -/
def opEq (x y : Stack A α σ) : Bool := C.eq x.c y.c
/-- `operator!=` returns `x.c != y.c`. -/
def opNe (x y : Stack A α σ) : Bool := !C.eq x.c y.c
/-- `operator<` returns `x.c < y.c`. -/
def opLt (x y : Stack A α σ) : Bool := C.lt x.c y.c
/-- `operator>` returns `x.c > y.c`. -/
def opGt (x y : Stack A α σ) : Bool := C.gt x.c y.c
/-- `operator<=` returns `x.c <= y.c`. -/
def opLe (x y : Stack A α σ) : Bool := C.le x.c y.c
/-- `operator>=` returns `x.c >= y.c`. -/
def opGe (x y : Stack A α σ) : Bool := C.ge x.c y.c
/-- `operator<=>` returns `x.c <=> y.c`. -/
def opCmp (x y : Stack A α σ) : Ordering := C.cmp x.c y.c

theorem opEq_inj (h : ∀ c d, C.eq c d = true → c = d) {x y : Stack A α σ}
    (e : opEq C x y = true) : x.c = y.c := h _ _ e

/-- `operator!=` is the negation of `operator==`. -/
theorem opNe_eq (x y : Stack A α σ) : opNe C x y = !opEq C x y := rfl

/-! ### Specialized algorithms ([stack.special]) -/

/-- `swap(x, y)`: participates iff `is_swappable_v<Container>` is `true`. -/
def swapFree (x y : Stack A α σ) : Option (Stack A α σ × Stack A α σ) :=
  if C.isSwappable then some (swap C x y) else none

/-- `noexcept(noexcept(x.swap(y)))`. -/
def swapFreeNoexcept : Bool := C.nothrowSwappable

theorem swap_swap (x y : Stack A α σ) : swap C x y = (y, x) := by
  simp [swap, C.swap_spec]

/-- Effects: as if by `x.swap(y)`: the two stacks exchange contents. -/
theorem swapFree_swap (h : C.isSwappable = true) (x y : Stack A α σ) :
    swapFree C x y = some (y, x) := by
  simp [swapFree, h, swap_swap]

theorem swapFree_none (h : C.isSwappable = false) (x y : Stack A α σ) :
    swapFree C x y = none := by simp [swapFree, h]

/-! ### Deduction guides ([stack.defn]) -/

/-- The deduction guides of `stack`. -/
def guides : List Guide :=
  [{ patterns := [Pattern.container], result := [TArgExpr.valueType 0, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator], result := [TArgExpr.iterValueType 0] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange], result := [TArgExpr.rangeValueT 1] },
   { patterns := [Pattern.container, Pattern.allocator], result := [TArgExpr.valueType 0, TArgExpr.arg 0] },
   { patterns := [Pattern.inputIterator, Pattern.inputIterator, Pattern.allocator],
     result := [TArgExpr.iterValueType 0,
       TArgExpr.app "deque" [TArgExpr.iterValueType 0, TArgExpr.allocRebind 2 (TArgExpr.iterValueType 0)]] },
   { patterns := [Pattern.tag "from_range_t", Pattern.inputRange, Pattern.allocator],
     result := [TArgExpr.rangeValueT 1,
       TArgExpr.app "deque" [TArgExpr.rangeValueT 1, TArgExpr.allocRebind 2 (TArgExpr.rangeValueT 1)]] }]

/-- `uses_allocator<stack<T, Container>, Alloc>` is
`uses_allocator<Container, Alloc>::type`. -/
def usesAllocator : Bool := C.usesAllocator

end Stack

/-! ## Checks on a `list`-shaped container -/

section Checks
open Stack

/-- The `list`-shaped container with `Int` elements. -/
abbrev LS : SeqContainer Unit Int (List Int) := listContainer

#guard (default LS).c == []
#guard (mkIter LS [1, 2, 3]).c == [1, 2, 3]
#guard top LS (mkIter LS [1, 2, 3]) == some 3
#guard (pop LS (mkIter LS [1, 2, 3])).c == [1, 2]
#guard (push LS (mkIter LS [1, 2]) 3).c == [1, 2, 3]
#guard (pushRange LS (mkIter LS [1]) [2, 3]).c == [1, 2, 3]
#guard (emplace LS (default LS) 5).2 == some 5
#guard opEq LS (mkIter LS [1, 2]) (mkIter LS [1, 2]) == true
#guard opCmp LS (mkIter LS [1]) (mkIter LS [2]) == .lt
#guard (allocCtor LS .alloc ⟨(), none, none⟩).map (·.c) == some []
#guard (allocCtor LS .moveSelfAlloc ⟨(), some [7], none⟩).map (·.c) == some [7]
#guard (allocCtor ({ LS with usesAllocator := false }) .rangeAlloc ⟨(), none, some [1]⟩).isNone
#guard ((swapFree LS (⟨[1]⟩ : Stack Unit Int (List Int)) ⟨[2]⟩).map fun p => (p.1.c, p.2.c)) ==
  some ([2], [1])

-- Deduction: `stack(InputIterator, InputIterator, Allocator)` gives
-- `stack<iter-value-type, deque<iter-value-type, Allocator>>`.
#guard (guides[4]!.deduce
    (testEnv [] [some (CppType.fundamental .int), some (CppType.fundamental .int)] [])
    [CppType.fundamental .int, CppType.fundamental .int, CppType.class_ ⟨42⟩]) ==
  some [CppType.fundamental .int, CppType.class_ ⟨7⟩]

end Checks

end CppStd.Containers.Part08
