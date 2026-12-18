import CppStd.Ranges.Part06.Basic

/-!
# [range.adjacent] Adjacent view

`adjacent_view`, its iterator and its sentinel.
-/

namespace CppStd.Ranges.Part06

/-! ## [range.adjacent.overview] -/

/-- [range.adjacent.overview]/2 What `views::adjacent<N>(E)` is
expression-equivalent to. -/
inductive AdjacentExpansion (E T : Type) where
  /-- `((void)E, auto(views::empty<tuple<>>))`. -/
  | discardThenEmptyTuple (e : E)
  /-- `adjacent_view<views::all_t<decltype((E))>, N>(E)`. -/
  | adjacentView (viewT : T) (N : Nat) (e : E)
  deriving Repr, DecidableEq

/-- [range.adjacent.overview]/2 The range adaptor object
`views::adjacent<N>`; `allT e` is `views::all_t<decltype((e))>` and
`isForward e` tells whether `decltype((e))` models `forward_range`. -/
def viewsAdjacent {E T : Type} (allT : E → T) (isForward : E → Bool) (N : Nat) (e : E) :
    AdjacentExpansion E T :=
  if N = 0 ∧ isForward e = true then .discardThenEmptyTuple e else .adjacentView (allT e) N e

/-- [range.adjacent.overview]/2 For `N > 0` the adaptor always constructs
an `adjacent_view`. -/
theorem viewsAdjacent_pos {E T : Type} (allT : E → T) (isForward : E → Bool) (N : Nat) (e : E)
    (h : 0 < N) : viewsAdjacent allT isForward N e = .adjacentView (allT e) N e := by
  unfold viewsAdjacent
  rw [ite_eq_right_iff]
  omega

example : viewsAdjacent (fun e => "all_t<" ++ e ++ ">") (fun _ => true) 0 "v" =
    .discardThenEmptyTuple "v" := by decide
example : viewsAdjacent (fun e => "all_t<" ++ e ++ ">") (fun _ => true) 2 "v" =
    .adjacentView "all_t<v>" 2 "v" := by decide

/-- [range.adjacent.overview]/3 *`REPEAT`*`(T, N)`: a pack of `N` types,
each of which denotes the same type as `T`. -/
def REPEAT {T : Type} (t : T) (N : Nat) : List T := List.replicate N t

/-- [range.adjacent.overview]/3 The pack has `N` members. -/
theorem REPEAT_length {T : Type} (t : T) (N : Nat) : (REPEAT t N).length = N := by
  simp [REPEAT]

/-- [range.adjacent.overview]/3 Each member denotes `T`. -/
theorem REPEAT_mem {T : Type} (t u : T) (N : Nat) (h : u ∈ REPEAT t N) : u = t := by
  simp [REPEAT] at h; exact h.2

/-! ## [range.adjacent.view] type level -/

/-- [range.adjacent.view] The constraints on the template arguments of
`adjacent_view<V, N>`: `forward_range<V> && view<V> && (N > 0)`. -/
def adjacentViewConstraints (v : ViewTraits) (N : Nat) : Bool :=
  v.nonConst.isForward && v.isView && decide (N > 0)

/-- [range.adjacent.view] Consequence of violating the template
constraints (e.g. `views::adjacent<0>` on a non-forward range,
[range.adjacent.overview]/2). -/
def adjacentViewConformance (v : ViewTraits) (N : Nat) : Conformance :=
  if adjacentViewConstraints v N then .wellFormed else .illFormed

/-- [range.adjacent.view] Which constrained members of `adjacent_view`
participate. -/
structure AdjacentViewMembers where
  /-- `adjacent_view()` : `requires default_initializable<V>`. -/
  defaultCtor : Bool
  /-- `base() const &` : `requires copy_constructible<V>`. -/
  baseCopy : Bool
  /-- `base() &&`. -/
  baseMove : Bool
  /-- `begin()` : `requires (!simple-view<V>)`. -/
  beginNonConst : Bool
  /-- `begin() const` : `requires range<const V>`. -/
  beginConst : Bool
  /-- `end()` : `requires (!simple-view<V>)`. -/
  endNonConst : Bool
  /-- `end() const` : `requires range<const V>`. -/
  endConst : Bool
  /-- `size()` : `requires sized_range<V>`. -/
  sizeNonConst : Bool
  /-- `size() const` : `requires sized_range<const V>`. -/
  sizeConst : Bool
  /-- `reserve_hint()` : `requires approximately_sized_range<V>`. -/
  reserveHintNonConst : Bool
  /-- `reserve_hint() const` : `requires approximately_sized_range<const V>`. -/
  reserveHintConst : Bool
  deriving Repr, DecidableEq

/-- [range.adjacent.view] The requires-clauses of the synopsis. -/
def adjacentViewMembers (v : ViewTraits) : AdjacentViewMembers where
  defaultCtor := v.defaultInitializable
  baseCopy := v.copyConstructible
  baseMove := true
  beginNonConst := !v.simple
  beginConst := v.const.isSome
  endNonConst := !v.simple
  endConst := v.const.isSome
  sizeNonConst := v.nonConst.sized
  sizeConst := (v.const.map (·.sized)).getD false
  reserveHintNonConst := v.nonConst.approxSized
  reserveHintConst := (v.const.map (·.approxSized)).getD false

/-- [range.adjacent.view] What `end()` returns:
`iterator<Const>(as-sentinel{}, ranges::begin(base_), ranges::end(base_))`
if `common_range<maybe-const<Const, V>>`, else
`sentinel<Const>(ranges::end(base_))`. -/
inductive AdjacentEndKind where
  | iterator | sentinel
  deriving Repr, DecidableEq

/-- [range.adjacent.view] Branch selection in `end()`. -/
def adjacentEndKind (base : RangeTraits) : AdjacentEndKind :=
  if base.common then .iterator else .sentinel

/-- [range.adjacent.view]/2 `size()`: `sz -= std::min<CT>(sz, N - 1)` where
`sz` is `ranges::size(base_)`.  (The casts between `ST` and
`CT = common_type_t<ST, size_t>` are not modeled: sizes are mathematical
naturals.) -/
def adjacentSize (sz N : Nat) : Nat := sz - min sz (N - 1)

/-- [range.adjacent.view]/3 `reserve_hint()`: the same computation applied
to `ranges::reserve_hint(base_)`, returned through *`to-unsigned-like`*. -/
def adjacentReserveHint (hint N : Nat) : Nat := hint - min hint (N - 1)

/-- [range.adjacent.overview]/1 If the original view has fewer than `N`
elements, the resulting view is empty. -/
theorem adjacentSize_eq_zero (sz N : Nat) (h : sz < N) : adjacentSize sz N = 0 := by
  unfold adjacentSize; omega

/-- [range.adjacent.view]/2 Otherwise there are `sz - (N - 1)` windows. -/
theorem adjacentSize_eq (sz N : Nat) (hN : 0 < N) (h : N ≤ sz) :
    adjacentSize sz N + N = sz + 1 := by
  unfold adjacentSize; omega

/-- [range.adjacent.view]/2 `adjacent<1>` preserves the size. -/
theorem adjacentSize_one (sz : Nat) : adjacentSize sz 1 = sz := by
  unfold adjacentSize; omega

/-- [range.adjacent.view]/2–3 `size()` and `reserve_hint()` perform the same
arithmetic. -/
theorem adjacentReserveHint_eq (h N : Nat) : adjacentReserveHint h N = adjacentSize h N := rfl

#guard adjacentSize 4 2 == 3
#guard adjacentSize 1 3 == 0

/-! ## [range.adjacent.iterator] type level -/

/-- [range.adjacent.iterator]/1 `iterator::iterator_concept`, from the
traits of *`Base`*. -/
def adjacentIteratorConcept (base : RangeTraits) : IterTag :=
  if base.isRandomAccess then .randomAccess
  else if base.isBidirectional then .bidirectional
  else .forward

/-- [range.adjacent.iterator] `iterator_category = input_iterator_tag`
(synopsis; always present). -/
def adjacentIteratorCategory : IterTag := .input

/-- [range.adjacent.iterator]/1 `iterator_concept` is at least forward and
never contiguous. -/
theorem adjacentIteratorConcept_bounds (base : RangeTraits) :
    (adjacentIteratorConcept base).derivedFrom .forward = true ∧
      adjacentIteratorConcept base ≠ .contiguous := by
  unfold adjacentIteratorConcept
  repeat' split
  all_goals simp [IterTag.derivedFrom, IterTag.rank]

/-- [range.adjacent.iterator] The member typedefs of
`adjacent_view::iterator<Const>` over a representation `T` of types. -/
structure AdjacentIterTypedefs (T : Type) where
  /-- `iterator_category = input_iterator_tag`. -/
  iteratorCategory : IterTag
  /-- `iterator_concept`. -/
  iteratorConcept : IterTag
  /-- `value_type = tuple<REPEAT(range_value_t<Base>, N)...>`. -/
  valueType : T
  /-- `difference_type = range_difference_t<Base>`. -/
  differenceType : T

/-- [range.adjacent.iterator] The typedefs of the synopsis; `tupleOf` is
`tuple<…>`, `valueT`/`diffT` are `range_value_t<Base>` and
`range_difference_t<Base>`. -/
def adjacentIterTypedefs {T : Type} (tupleOf : List T → T) (base : RangeTraits) (N : Nat)
    (valueT diffT : T) : AdjacentIterTypedefs T where
  iteratorCategory := adjacentIteratorCategory
  iteratorConcept := adjacentIteratorConcept base
  valueType := tupleOf (REPEAT valueT N)
  differenceType := diffT

/-- [range.adjacent.iterator] The members of
`adjacent_view::iterator<Const>` (synopsis). -/
inductive AdjIterMember where
  | convertingCtor | deref | preInc | postInc | preDec | postDec
  | plusAssign | minusAssign | subscript | eq | lt | gt | le | ge | threeWay
  | plus | plusRev | minus | difference | iterMove | iterSwap
  deriving Repr, DecidableEq

/-- [range.adjacent.iterator] The *requires-clause* of each member, from
the traits of *`Base`* and `convertible_to<iterator_t<V>,
iterator_t<Base>>`.  The defaulted postfix `operator--(int)` is usable only
when the prefix form is. -/
def adjIterMemberAvailable (c : Bool) (base : RangeTraits) (iterConvertible : Bool) :
    AdjIterMember → Bool
  | .convertingCtor => c && iterConvertible
  | .deref | .preInc | .postInc | .eq | .iterMove => true
  | .preDec | .postDec => base.isBidirectional
  | .plusAssign | .minusAssign | .subscript | .lt | .gt | .le | .ge | .plus | .plusRev | .minus =>
      base.isRandomAccess
  | .threeWay => base.isRandomAccess && base.iterThreeWay
  | .difference => base.iterSized
  | .iterSwap => base.swappable

/-- [range.adjacent.iterator]/30 The exception specification of
`iter_move`: `noexcept(ranges::iter_move(declval<const iterator_t<Base>&>()))
&& is_nothrow_move_constructible_v<range_rvalue_reference_t<Base>>`. -/
def adjIterMoveNoexcept (base : RangeTraits) : Bool :=
  base.nothrowIterMove && base.nothrowMoveRvalueRef

/-- [range.adjacent.iterator]/33 The exception specification of
`iter_swap`: `noexcept(ranges::iter_swap(declval<iterator_t<Base>>(),
declval<iterator_t<Base>>()))`. -/
def adjIterSwapNoexcept (base : RangeTraits) : Bool := base.nothrowIterSwap

/-! ## [range.adjacent.iterator] value level -/

/-- [range.iter.op.next] `ranges::next(i, 1, bound)`: `i` advanced by one
step unless it already equals `bound`. -/
def boundedNext (V : Range) (i : V.Iter) (bound : V.Sent) : V.Iter :=
  if V.seq i bound then i else V.next i

/-- [range.iter.op.prev] `ranges::prev(i, 1, bound)`: `i` moved back by one
step unless it already equals `bound`. -/
def boundedPrev (V : Range) (i bound : V.Iter) : V.Iter :=
  if V.ieq i bound then i else V.prev i

/-- [range.adjacent.iterator] `adjacent_view::iterator`: the
exposition-only member *`current_`*, an `array<iterator_t<Base>, N>`. -/
structure AdjIter (V : Range) (N : Nat) where
  /-- *`current_`*. -/
  current : Fin N → V.Iter

/-- `tuple<REPEAT(range_reference_t<Base>, N)...>`: the result type of
`operator*`. -/
abbrev AdjElem (V : Range) (N : Nat) : Type := Fin N → V.Elem

namespace AdjIter
variable {V : Range} {N : Nat}

/-- `current_.back()` (`N > 0`). -/
def back [NeZero N] (it : AdjIter V N) : V.Iter :=
  it.current ⟨N - 1, Nat.sub_one_lt (NeZero.ne N)⟩

/-- `current_.front()` (`N > 0`). -/
def front [NeZero N] (it : AdjIter V N) : V.Iter :=
  it.current ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩

/-- [range.adjacent.iterator]/3 Postcondition of `iterator(first, last)`:
`current_[0] == first`, and for every `1 ≤ i < N`,
`current_[i] == ranges::next(current_[i-1], 1, last)`. -/
def BeginPost (it : AdjIter V N) (first : V.Iter) (last : V.Sent) : Prop :=
  (∀ h : 0 < N, V.ieq (it.current ⟨0, h⟩) first = true) ∧
  ∀ (i : Nat) (h : i + 1 < N),
    V.ieq (it.current ⟨i + 1, h⟩) (boundedNext V (it.current ⟨i, by omega⟩) last) = true

/-- [range.adjacent.iterator]/3 `iterator(first, last)`: the array
satisfying the postcondition. -/
def mkBegin (first : V.Iter) (last : V.Sent) : AdjIter V N :=
  ⟨fun i => Nat.repeat (fun x => boundedNext V x last) i.val first⟩

/-- [range.adjacent.iterator]/3 The constructor establishes its
postcondition (given that `==` on iterators is reflexive,
[concept.equalitycomparable]). -/
theorem mkBegin_post (hrefl : ∀ x, V.ieq x x = true) (first : V.Iter) (last : V.Sent) :
    (mkBegin first last : AdjIter V N).BeginPost first last :=
  ⟨fun _ => hrefl _, fun _ _ => hrefl _⟩

/-- [range.adjacent.iterator]/4 Postcondition of `iterator(as-sentinel,
first, last)`: if *`Base`* does not model `bidirectional_range`, each
element of *`current_`* equals `last`; otherwise `current_[N-1] == last`
and for every `0 ≤ i < N - 1`,
`current_[i] == ranges::prev(current_[i+1], 1, first)`. -/
def EndPost (bidi : Bool) (it : AdjIter V N) (first last : V.Iter) : Prop :=
  if bidi then
    (∀ h : 0 < N, V.ieq (it.current ⟨N - 1, by omega⟩) last = true) ∧
    ∀ (i : Nat) (h : i + 1 < N),
      V.ieq (it.current ⟨i, by omega⟩) (boundedPrev V (it.current ⟨i + 1, h⟩) first) = true
  else ∀ i, V.ieq (it.current i) last = true

/-- [range.adjacent.iterator]/4 `iterator(as-sentinel, first, last)`. -/
def mkEnd (bidi : Bool) (first last : V.Iter) : AdjIter V N :=
  ⟨fun i => if bidi then Nat.repeat (fun x => boundedPrev V x first) (N - 1 - i.val) last else last⟩

/-- [range.adjacent.iterator]/4 The constructor establishes its
postcondition. -/
theorem mkEnd_post (hrefl : ∀ x, V.ieq x x = true) (bidi : Bool) (first last : V.Iter) :
    (mkEnd bidi first last : AdjIter V N).EndPost bidi first last := by
  cases bidi with
  | false => intro i; simp [mkEnd, hrefl]
  | true =>
    refine ⟨fun h => ?_, fun i h => ?_⟩
    · simp [mkEnd, Nat.repeat, hrefl]
    · have e : N - 1 - i = (N - 1 - (i + 1)) + 1 := by omega
      simp [mkEnd, e, Nat.repeat, hrefl]

/-- [range.adjacent.iterator]/5 `iterator(iterator<!Const> i)`: initializes
each element of *`current_`* with the corresponding element of
`i.current_` as an xvalue; `conv` is the conversion
`iterator_t<V> → iterator_t<Base>`. -/
def convert {W : Range} (conv : V.Iter → W.Iter) (it : AdjIter V N) : AdjIter W N :=
  ⟨fun i => conv (it.current i)⟩

/-- [range.adjacent.iterator]/6 `operator*`:
`tuple-transform([](auto& i) -> decltype(auto) { return *i; }, current_)`. -/
def deref (st : V.Store) (it : AdjIter V N) : Option (AdjElem V N) :=
  optTuple fun i => V.deref st (it.current i)

/-- Apply the same step to every element of *`current_`*. -/
def mapAll (f : V.Iter → V.Iter) (it : AdjIter V N) : AdjIter V N := ⟨fun i => f (it.current i)⟩

/-- [range.adjacent.iterator]/8,11,14,17 The common shape of the
postconditions of `++`, `--`, `+=`, `-=`: each element of *`current_`* is
equal to `f(i)`, where `i` is the value of that element before the call. -/
def StepPost (f : V.Iter → V.Iter) (old new : AdjIter V N) : Prop :=
  ∀ i, V.ieq (new.current i) (f (old.current i)) = true

/-- [range.adjacent.iterator]/8,11,14,17 `mapAll f` establishes
`StepPost f`. -/
theorem mapAll_post (hrefl : ∀ x, V.ieq x x = true) (f : V.Iter → V.Iter) (it : AdjIter V N) :
    StepPost f it (it.mapAll f) := fun _ => hrefl _

/-- [range.adjacent.iterator]/7 Precondition of `operator++`:
`current_.back()` is incrementable. -/
def incPre [NeZero N] (it : AdjIter V N) : Bool := V.incrementable it.back

/-- [range.adjacent.iterator]/8–9 `operator++()`: each element becomes
`ranges::next(i)`; returns `*this` (the updated iterator). -/
def inc (it : AdjIter V N) : AdjIter V N := it.mapAll V.next

/-- [range.adjacent.iterator]/8 Postcondition of `operator++`. -/
theorem inc_post (hrefl : ∀ x, V.ieq x x = true) (it : AdjIter V N) :
    StepPost V.next it it.inc := mapAll_post hrefl _ it

/-- [range.adjacent.iterator]/10 Precondition of `operator--`:
`current_.front()` is decrementable. -/
def decPre [NeZero N] (it : AdjIter V N) : Bool := V.decrementable it.front

/-- [range.adjacent.iterator]/11–12 `operator--()`: each element becomes
`ranges::prev(i)`; returns `*this`. -/
def dec (it : AdjIter V N) : AdjIter V N := it.mapAll V.prev

/-- [range.adjacent.iterator]/11 Postcondition of `operator--`. -/
theorem dec_post (hrefl : ∀ x, V.ieq x x = true) (it : AdjIter V N) :
    StepPost V.prev it it.dec := mapAll_post hrefl _ it

/-- [range.adjacent.iterator]/13 Precondition of `operator+=`:
`current_.back() + x` has well-defined behavior. -/
def addAssignPre [NeZero N] (it : AdjIter V N) (x : Int) : Bool := V.advanceable it.back x

/-- [range.adjacent.iterator]/14–15 `operator+=(x)`: each element becomes
`i + x`; returns `*this`. -/
def addAssign (it : AdjIter V N) (x : Int) : AdjIter V N := it.mapAll (V.advance · x)

/-- [range.adjacent.iterator]/14 Postcondition of `operator+=`. -/
theorem addAssign_post (hrefl : ∀ x, V.ieq x x = true) (it : AdjIter V N) (x : Int) :
    StepPost (V.advance · x) it (it.addAssign x) := mapAll_post hrefl _ it

/-- [range.adjacent.iterator]/16 Precondition of `operator-=`:
`current_.front() - x` has well-defined behavior. -/
def subAssignPre [NeZero N] (it : AdjIter V N) (x : Int) : Bool := V.advanceable it.front (-x)

/-- [range.adjacent.iterator]/17–18 `operator-=(x)`: each element becomes
`i - x`; returns `*this`. -/
def subAssign (it : AdjIter V N) (x : Int) : AdjIter V N := it.mapAll (V.advance · (-x))

/-- [range.adjacent.iterator]/17 Postcondition of `operator-=`. -/
theorem subAssign_post (hrefl : ∀ x, V.ieq x x = true) (it : AdjIter V N) (x : Int) :
    StepPost (V.advance · (-x)) it (it.subAssign x) := mapAll_post hrefl _ it

/-- [range.adjacent.iterator]/7,10,13,16 Calling one of `++`, `--`, `+=`,
`-=` with its precondition violated is undefined behavior
([structure.specifications]). -/
def stepBehavior (pre : Bool) : BehaviorClass := behaviorOf pre

/-- [range.adjacent.iterator]/19 `operator[](n)`:
`tuple-transform([&](auto& i) -> decltype(auto) { return i[n]; }, current_)`,
where `i[n]` is `*(i + n)`. -/
def index (st : V.Store) (it : AdjIter V N) (k : Int) : Option (AdjElem V N) :=
  optTuple fun i => V.deref st (V.advance (it.current i) k)

/-- [range.adjacent.iterator]/20 `operator==`:
`x.current_.back() == y.current_.back()`. -/
def eq [NeZero N] (x y : AdjIter V N) : Bool := V.ieq x.back y.back

/-- [range.adjacent.iterator]/21 `operator<`:
`x.current_.back() < y.current_.back()`. -/
def lt [NeZero N] (x y : AdjIter V N) : Bool := V.icmp x.back y.back == .lt

/-- [range.adjacent.iterator]/22 `operator>`: `return y < x;`. -/
def gt [NeZero N] (x y : AdjIter V N) : Bool := lt y x

/-- [range.adjacent.iterator]/23 `operator<=`: `return !(y < x);`. -/
def le [NeZero N] (x y : AdjIter V N) : Bool := !lt y x

/-- [range.adjacent.iterator]/24 `operator>=`: `return !(x < y);`. -/
def ge [NeZero N] (x y : AdjIter V N) : Bool := !lt x y

/-- [range.adjacent.iterator]/25 `operator<=>`:
`x.current_.back() <=> y.current_.back()`. -/
def cmp [NeZero N] (x y : AdjIter V N) : Ordering := V.icmp x.back y.back

/-- [range.adjacent.iterator]/21–25 The relational operators are consistent
with `<=>`: `x < y` iff `(x <=> y) < 0`, `x > y` iff `(y <=> x) < 0`. -/
theorem lt_iff_cmp [NeZero N] (x y : AdjIter V N) :
    (lt x y = true ↔ cmp x y = .lt) ∧ (gt x y = true ↔ cmp y x = .lt) := by
  simp [lt, gt, cmp]

/-- [range.adjacent.iterator]/23–24 `x <= y` is `y >= x`. -/
theorem le_eq_ge_swap [NeZero N] (x y : AdjIter V N) : le x y = ge y x := rfl

/-- [range.adjacent.iterator]/26 `operator+(i, n)`:
`auto r = i; r += n; return r;`. -/
def plus (it : AdjIter V N) (k : Int) : AdjIter V N := it.addAssign k

/-- [range.adjacent.iterator]/26 `operator+(n, i)`: same effects. -/
def plusRev (k : Int) (it : AdjIter V N) : AdjIter V N := it.addAssign k

/-- [range.adjacent.iterator]/27 `operator-(i, n)`:
`auto r = i; r -= n; return r;`. -/
def minus (it : AdjIter V N) (k : Int) : AdjIter V N := it.subAssign k

/-- [range.adjacent.iterator]/28 `operator-(x, y)`:
`return x.current_.back() - y.current_.back();`. -/
def dist [NeZero N] (x y : AdjIter V N) : Int := V.idist x.back y.back

/-- [range.adjacent.iterator]/29 `iter_move(i)`:
`tuple-transform(ranges::iter_move, i.current_)`. -/
def iterMove (st : V.Store) (it : AdjIter V N) : Option (Fin N → V.RRef) :=
  optTuple fun i => V.iterMove st (it.current i)

/-- [range.adjacent.iterator]/31 Precondition of `iter_swap(l, r)`: none of
the iterators in `l.current_` is equal to an iterator in `r.current_`. -/
def iterSwapPre (l r : AdjIter V N) : Bool :=
  allIdx N fun i => allIdx N fun j => !V.ieq (l.current i) (r.current j)

/-- [range.adjacent.iterator]/32 `iter_swap(l, r)`: for every `0 ≤ i < N`,
performs `ranges::iter_swap(l.current_[i], r.current_[i])` (in increasing
`i`). -/
def iterSwap (st : V.Store) (l r : AdjIter V N) : V.Store :=
  (List.finRange N).foldl (fun s i => V.swap s (l.current i) (r.current i)) st

/-- [range.adjacent.iterator]/31 Violating the precondition of `iter_swap`
is undefined behavior. -/
def iterSwapBehavior (l r : AdjIter V N) : BehaviorClass := behaviorOf (iterSwapPre l r)

/-- [range.adjacent.iterator]/31 The precondition says exactly that no
iterator of `l` equals one of `r`. -/
theorem iterSwapPre_iff (l r : AdjIter V N) :
    iterSwapPre l r = true ↔ ∀ i j, V.ieq (l.current i) (r.current j) = false := by
  simp [iterSwapPre, allIdx_iff]

/-- [range.adjacent.iterator]/2 Invoking a non-const member function `op`
of *`iterator`* (`++`, `--`, `+=`, `-=`, each of which may exit via an
exception `ε` thrown by an operation on an underlying iterator): if the
invocation exits via an exception, the iterator acquires a singular
value. -/
def invokeNonConst {ε : Type} (op : AdjIter V N → Except ε (AdjIter V N)) (it : AdjIter V N) :
    IterState (AdjIter V N) × Option ε := runNonConst op it

/-- [range.adjacent.iterator]/2 An exceptional exit leaves a singular
value; a normal one leaves the value the member produced. -/
theorem invokeNonConst_spec {ε : Type} (op : AdjIter V N → Except ε (AdjIter V N))
    (it : AdjIter V N) :
    (∀ e, op it = .error e → invokeNonConst op it = (.singular, some e)) ∧
    (∀ j, op it = .ok j → invokeNonConst op it = (.value j, none)) := by
  constructor <;> intro x h <;> simp [invokeNonConst, runNonConst, h]

/-- [range.adjacent.iterator]/19 `it[k]` is `*(it + k)`. -/
theorem index_eq_deref_plus (st : V.Store) (it : AdjIter V N) (k : Int) :
    it.index st k = (it.plus k).deref st := rfl

end AdjIter

/-! ## [range.adjacent.sentinel] -/

/-- [range.adjacent.sentinel] The constrained members of
`adjacent_view::sentinel<Const>` (synopsis). -/
inductive AdjSentMember where
  | convertingCtor
  /-- `operator==(const iterator<OtherConst>&, const sentinel&)`. -/
  | eq (otherConst : Bool)
  /-- Both `operator-` overloads. -/
  | difference (otherConst : Bool)
  deriving Repr, DecidableEq

/-- [range.adjacent.sentinel] The *requires-clause* of each member of
`adjacent_view::sentinel<Const>`. -/
def adjSentMemberAvailable (c : Bool) (v : ViewTraits) : AdjSentMember → Bool
  | .convertingCtor => c && v.sentConvertible
  | .eq oc => v.sentinelFor c oc
  | .difference oc => v.sizedSentinelFor c oc

/-- [range.adjacent.sentinel] `adjacent_view::sentinel`: the
exposition-only member *`end_`*. -/
structure AdjSent (V : Range) where
  /-- *`end_`*. -/
  end_ : V.Sent

namespace AdjSent
variable {V : Range} {N : Nat} [NeZero N]

/-- [range.adjacent.sentinel]/1 `explicit sentinel(sentinel_t<Base> end)`:
initializes *`end_`* with `end`. -/
def ofEnd (e : V.Sent) : AdjSent V := ⟨e⟩

/-- [range.adjacent.sentinel]/2 `sentinel(sentinel<!Const> i)`: initializes
*`end_`* with `std::move(i.end_)`; `conv` is the conversion
`sentinel_t<V> → sentinel_t<Base>`. -/
def convert {W : Range} (conv : V.Sent → W.Sent) (s : AdjSent V) : AdjSent W := ⟨conv s.end_⟩

/-- [range.adjacent.sentinel]/3 `operator==(x, y)`:
`return x.current_.back() == y.end_;`. -/
def eq (x : AdjIter V N) (y : AdjSent V) : Bool := V.seq x.back y.end_

/-- [range.adjacent.sentinel]/4 `operator-(x, y)`:
`return x.current_.back() - y.end_;`. -/
def dist (x : AdjIter V N) (y : AdjSent V) : Int := V.sdist x.back y.end_

/-- [range.adjacent.sentinel]/5 `operator-(y, x)`:
`return y.end_ - x.current_.back();`, where `s - i` is `-(i - s)`
([iterator.concept.sizedsentinel]). -/
def distRev (y : AdjSent V) (x : AdjIter V N) : Int := -(V.sdist x.back y.end_)

/-- [range.adjacent.sentinel]/4–5 The two differences are opposite. -/
theorem distRev_add_dist (x : AdjIter V N) (y : AdjSent V) : distRev y x + dist x y = 0 := by
  simp [distRev, dist]; omega

end AdjSent

/-! ## [range.adjacent.view] value level -/

/-- [range.adjacent.view] `adjacent_view<V, N>`: the exposition-only member
*`base_`*. -/
structure AdjacentView (N : Nat) where
  /-- *`base_`*. -/
  base_ : Range

/-- [range.adjacent.view] The result of `end()`. -/
inductive AdjEnd (V : Range) (N : Nat) where
  | sent (s : AdjSent V)
  | iter (i : AdjIter V N)

namespace AdjacentView
variable {N : Nat}

/-- [range.adjacent.view]/1 `explicit adjacent_view(V base)`: initializes
*`base_`* with `std::move(base)`. -/
def ofBase (base : Range) : AdjacentView N := ⟨base⟩

/-- [range.adjacent.view] `base()`: `return base_;` (or
`std::move(base_)`). -/
def base (v : AdjacentView N) : Range := v.base_

/-- [range.adjacent.view] `begin()`:
`iterator<Const>(ranges::begin(base_), ranges::end(base_))`. -/
def begin (v : AdjacentView N) : AdjIter v.base_ N := .mkBegin v.base_.begin v.base_.end_

/-- [range.adjacent.view] `end()`: for a common base,
`iterator<Const>(as-sentinel{}, ranges::begin(base_), ranges::end(base_))`
(`bidi` says whether *`Base`* models `bidirectional_range`); otherwise
`sentinel<Const>(ranges::end(base_))`.  `none` if the iterator branch is
requested for a base whose end is not an iterator. -/
def end_ (v : AdjacentView N) (bidi : Bool) : AdjacentEndKind → Option (AdjEnd v.base_ N)
  | .sentinel => some (.sent (.ofEnd v.base_.end_))
  | .iterator => v.base_.endIter.map fun e => .iter (.mkEnd bidi v.base_.begin e)

/-- [range.adjacent.view]/2 `size()`. -/
def size (v : AdjacentView N) : Nat := adjacentSize v.base_.size N

/-- [range.adjacent.view]/3 `reserve_hint()`. -/
def reserveHint (v : AdjacentView N) : Nat := adjacentReserveHint v.base_.reserveHint N

/-- [range.adjacent.view] `it == end()`. -/
def atEnd [NeZero N] (v : AdjacentView N) (bidi : Bool) (k : AdjacentEndKind)
    (it : AdjIter v.base_ N) : Bool :=
  match v.end_ bidi k with
  | some (.sent s) => AdjSent.eq it s
  | some (.iter e) => AdjIter.eq it e
  | none => true

/-- [range.adjacent.overview]/1 The sequence of windows an `adjacent_view`
produces ([stmt.ranged]). -/
def toList [NeZero N] (v : AdjacentView N) (bidi : Bool) (k : AdjacentEndKind) (fuel : Nat) :
    List (AdjElem v.base_ N) :=
  collect (v.atEnd bidi k) (AdjIter.deref v.base_.init) AdjIter.inc fuel v.begin

end AdjacentView

/-- [range.adjacent.view] The range properties of
*`maybe-const`*`<Const, adjacent_view<V, N>>` seen as a range, derived from
the synopsis (used by `adjacent_transform_view`, whose *`InnerView`* is an
`adjacent_view`). -/
def adjacentRangeTraits (v : ViewTraits) (c : Bool) : Option RangeTraits :=
  -- A non-const `adjacent_view` over a simple view only has the const
  -- `begin`, yielding `iterator<true>`.
  (v.mc (c || v.simple)).map fun r =>
    { concept := adjacentIteratorConcept r
      category := adjacentIteratorCategory
      common := r.common
      sized := r.sized
      approxSized := r.approxSized
      iterEqComparable := true
      iterThreeWay := r.isRandomAccess && r.iterThreeWay
      iterSized := r.iterSized
      swappable := r.swappable
      nothrowIterMove := adjIterMoveNoexcept r
      nothrowMoveRvalueRef := true
      nothrowIterSwap := adjIterSwapNoexcept r }

/-- [range.adjacent.view] `adjacent_view<V, N>` as a view type. -/
def adjacentViewTraits (v : ViewTraits) : Option ViewTraits :=
  (adjacentRangeTraits v false).map fun r =>
    { nonConst := r
      const := adjacentRangeTraits v true
      simple := v.simple
      iterConvertible := v.iterConvertible
      sentConvertible := v.sentConvertible
      sentinelFor := v.sentinelFor
      sizedSentinelFor := v.sizedSentinelFor
      copyConstructible := v.copyConstructible
      defaultInitializable := v.defaultInitializable }

/-! ## The list-backed model -/

/-- [range.adjacent.iterator]/3 For a list-backed base of length `len`, the
`i`-th iterator of `begin()` is at position `min i len`. -/
theorem ofList_begin_current {α : Type} (xs : List α) (c : Bool) (k : Nat) :
    Nat.repeat (fun x => boundedNext (Range.ofList xs c) x xs.length) k (0 : Nat) =
      min k xs.length := by
  induction k with
  | zero => show (0 : Nat) = min 0 xs.length; omega
  | succ k ih =>
    simp only [Nat.repeat, ih]
    show (if (min k xs.length == xs.length) = true then min k xs.length
      else min k xs.length + 1) = _
    by_cases h : min k xs.length = xs.length
    · have e : (min k xs.length == xs.length) = true := by simpa using h
      simp only [e, ↓reduceIte]; omega
    · have e : (min k xs.length == xs.length) = false := by simpa using h
      simp only [e, Bool.false_eq_true, ↓reduceIte]; omega

/-- [range.adjacent.overview]/1 For a list-backed base, `begin() == end()`
(the view is empty) iff the base has fewer than `N` elements. -/
theorem ofList_begin_atEnd_iff {α : Type} (xs : List α) (c : Bool) (N : Nat) [NeZero N] :
    AdjSent.eq (AdjacentView.ofBase (N := N) (Range.ofList xs c)).begin
        (.ofEnd (Range.ofList xs c).end_) = true ↔ xs.length < N := by
  have h := ofList_begin_current xs c (N - 1)
  have hN := NeZero.ne N
  show ((Nat.repeat (fun x => boundedNext (Range.ofList xs c) x xs.length) (N - 1) (0 : Nat)) ==
    xs.length) = true ↔ _
  rw [h, beq_iff_eq]
  show ((min (N - 1) xs.length : Nat) = xs.length) ↔ xs.length < N
  omega

/-! ## Examples -/

/-- [range.adjacent.overview]/2 Example: `vector v = {1, 2, 3, 4};`
viewed through `views::adjacent<2>`. -/
def exAdjacent : AdjacentView 2 := .ofBase (Range.ofList [1, 2, 3, 4])

-- prints `(1, 2) (2, 3) (3, 4)`, with either form of `end()`.
#guard (exAdjacent.toList true .iterator 10).map (fun t => List.ofFn fun i => (t i : Nat)) == [[1, 2], [2, 3], [3, 4]]
#guard (exAdjacent.toList true .sentinel 10).map (fun t => List.ofFn fun i => (t i : Nat)) == [[1, 2], [2, 3], [3, 4]]
#guard exAdjacent.size == 3
-- Fewer than `N` elements: empty.
#guard ((AdjacentView.ofBase (N := 3) (Range.ofList [1, 2])).toList true .sentinel 10).map
    (fun t => List.ofFn fun i => (t i : Nat)) == []
-- [range.adjacent.iterator]/4: the end iterator of a bidirectional base is
-- the last window slid to the end; a forward-only one is all `last`.
#guard List.ofFn (AdjIter.mkEnd (V := Range.ofList [1, 2, 3, 4]) (N := 2) true 0 4).current == [3, 4]
#guard List.ofFn (AdjIter.mkEnd (V := Range.ofList [1, 2, 3, 4]) (N := 2) false 0 4).current == [4, 4]
#guard List.ofFn (AdjIter.mkEnd (V := Range.ofList [1]) (N := 3) true 0 1).current == [0, 0, 1]
-- [range.adjacent.iterator]/3: `begin()` of a short range saturates at `last`.
#guard List.ofFn (AdjIter.mkBegin (V := Range.ofList [1]) (N := 3) 0 1).current == [0, 1, 1]
-- [range.adjacent.iterator]/19, 28: subscript and difference.
#guard (exAdjacent.begin.index exAdjacent.base_.init 2).map (fun t => List.ofFn fun i => (t i : Nat)) == some [3, 4]
#guard AdjIter.dist (exAdjacent.begin.plus 2) exAdjacent.begin == 2
-- [range.adjacent.iterator]/31–32: swapping windows 0 and 2 of `{1,2,3,4}`.
#guard AdjIter.iterSwapPre exAdjacent.begin (exAdjacent.begin.plus 2)
#guard AdjIter.iterSwap (V := Range.ofList [1, 2, 3, 4]) [1, 2, 3, 4] exAdjacent.begin
    (exAdjacent.begin.plus 2) == [3, 4, 1, 2]
#guard !AdjIter.iterSwapPre exAdjacent.begin (exAdjacent.begin.plus 1)
#guard AdjIter.iterSwapBehavior exAdjacent.begin (exAdjacent.begin.plus 1) == .undefined
-- [range.adjacent.iterator]/7: the end iterator is not incrementable.
#guard AdjIter.stepBehavior (exAdjacent.begin.plus 3).incPre == .undefined
#guard AdjIter.stepBehavior exAdjacent.begin.incPre == .defined

example : adjacentIteratorConcept vectorTraits = .randomAccess := by decide
example : adjacentIteratorConcept listTraits = .bidirectional := by decide
example : adjacentEndKind vectorTraits = .iterator := by decide
example : (adjacentViewMembers (.simpleOf vectorTraits)).beginNonConst = false := by decide
example : adjacentViewConformance (.simpleOf vectorTraits) 0 = .illFormed := by decide

end CppStd.Ranges.Part06
