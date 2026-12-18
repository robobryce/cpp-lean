import CppStd.Ranges.Part07.Basic

/-!
# [range.slide]: [range.slide.overview], [range.slide.view],
[range.slide.iterator], [range.slide.sentinel]
-/

namespace CppStd.Ranges.Part07

/-! ## [range.slide.overview] -/

/-- [range.slide.overview]/1: `slide_view` takes a view and a number `N` and
produces a view whose `M`-th element is a view over the `M`-th through
`(M + N - 1)`-th elements of the original view.  If the original view has
fewer than `N` elements, the resulting view is empty. -/
def slide (n : Nat) (l : List α) : List (List α) :=
  (List.range (l.length + 1 - n)).map fun m => (l.drop m).take n

/-- [range.slide.overview]/2 example: `{1,2,3,4} | views::slide(2)` prints
`[1, 2] [2, 3] [3, 4]`. -/
example : slide 2 [1, 2, 3, 4] = [[1, 2], [2, 3], [3, 4]] := by decide

/-- [range.slide.overview]/1: fewer than `N` elements gives an empty view. -/
theorem slide_eq_nil {n : Nat} {l : List α} (h : l.length < n) : slide n l = [] := by
  have : l.length + 1 - n = 0 := by omega
  simp [slide, this]

/-- [range.slide.overview]/1: the number of windows is
`max(0, size - N + 1)` (cf. [range.slide.view]/9). -/
theorem slide_length (n : Nat) (l : List α) : (slide n l).length = l.length + 1 - n := by
  simp [slide]

/-- [range.slide.overview]/1: the `M`-th element is the window of `N`
elements starting at the `M`-th element. -/
theorem slide_getElem? {n m : Nat} {l : List α} (h : m + n ≤ l.length) :
    (slide n l)[m]? = some ((l.drop m).take n) := by
  have : m < l.length + 1 - n := by omega
  simp [slide, List.getElem?_map, List.getElem?_range this]

/-- [range.slide.overview]/1: every window has exactly `N` elements. -/
theorem slide_window_length {n : Nat} {l w : List α} (h : w ∈ slide n l) : w.length = n := by
  simp only [slide, List.mem_map, List.mem_range] at h
  obtain ⟨m, hm, rfl⟩ := h
  simp only [List.length_take, List.length_drop]
  omega

/-! ## [range.slide.view] -/

/-- [range.slide.view] synopsis: `slide-caches-nothing<V>` =
`random_access_range<V> && sized_range<V>`. -/
def slideCachesNothing (c : RangeConcepts) : Bool := c.randomAccess && c.sized

/-- [range.slide.view] synopsis: `slide-caches-last<V>` =
`!slide-caches-nothing<V> && bidirectional_range<V> && common_range<V>`. -/
def slideCachesLast (c : RangeConcepts) : Bool :=
  !slideCachesNothing c && c.bidirectional && c.common

/-- [range.slide.view] synopsis: `slide-caches-first<V>` =
`!slide-caches-nothing<V> && !slide-caches-last<V>`. -/
def slideCachesFirst (c : RangeConcepts) : Bool :=
  !slideCachesNothing c && !slideCachesLast c

/-- [range.slide.view] synopsis: the three caching concepts partition all
range types: exactly one of them holds. -/
theorem slideCaches_partition (c : RangeConcepts) :
    (slideCachesNothing c && !slideCachesLast c && !slideCachesFirst c) ||
    (!slideCachesNothing c && slideCachesLast c && !slideCachesFirst c) ||
    (!slideCachesNothing c && !slideCachesLast c && slideCachesFirst c) = true := by
  unfold slideCachesFirst slideCachesLast
  cases slideCachesNothing c <;> cases c.bidirectional <;> cases c.common <;> rfl

/-- [range.slide.iterator] synopsis: the exposition-only data members of
`slide_view<V>::iterator<Const>`: `current_`, `last_ele_` (present only if
*Base* models *slide-caches-first*; `none` models absence), and `n_ = 0`. -/
structure SlideIterator where
  current : Int := 0
  lastEle : Option Int := none
  n : Int := 0
  deriving Repr, DecidableEq

/-- [range.slide.sentinel] synopsis: the exposition-only data member `end_`
of `slide_view<V>::sentinel`, value-initialized by default. -/
structure SlideSentinel where
  end_ : Int := 0
  deriving Repr, DecidableEq

/-- [range.slide.view] synopsis: the exposition-only data members `base_`
and `n_`, together with the caches that [range.slide.view]/4 and /7 require
(`begin()` result when `V` models *slide-caches-first*, `end()` result when
`V` models *slide-caches-last*). -/
structure SlideView (α : Type) where
  base : List α
  n : Int
  cachedBegin : Option SlideIterator := none
  cachedEnd : Option SlideIterator := none
  deriving Repr, DecidableEq

namespace SlideIterator

/-- [range.slide.iterator]/3: `iterator(current, n)`, requires
`!slide-caches-first<Base>`: initializes `current_` with `current` and `n_`
with `n`. -/
def ctor (current : Int) (n : Int) : SlideIterator := { current := current, n := n }

/-- [range.slide.iterator]/4: `iterator(current, last_ele, n)`, requires
`slide-caches-first<Base>`: initializes `current_`, `last_ele_`, `n_`. -/
def ctorCached (current lastEle : Int) (n : Int) : SlideIterator :=
  { current := current, lastEle := some lastEle, n := n }

/-- [range.slide.iterator] synopsis: which of the two exposition-only
constructors is viable for a given *Base*; `cached = true` selects the
three-argument one. -/
def ctorConstraint (base : RangeConcepts) (cached : Bool) : Bool :=
  if cached then slideCachesFirst base else !slideCachesFirst base

end SlideIterator

namespace SlideView

/-- [range.slide.view] synopsis: `slide_view<V>` requires `forward_range<V>`
and `view<V>`. -/
def classConstraint (V : ViewType) : Bool := V.self.forward

/-- [range.slide.view]/1–2: `slide_view(V base, range_difference_t<V> n)`.
*Preconditions:* `n > 0`.  *Effects:* initializes `base_` with
`std::move(base)` and `n_` with `n`. -/
def ctor (base : List α) (n : Int) : Checked (SlideView α) :=
  expects (n > 0) (.ok { base := base, n := n })

/-- [range.slide.view] synopsis: `base() const &` requires
`copy_constructible<V>`; `base() &&` is unconstrained. -/
def baseConstraint (V : ViewType) (rvalueThis : Bool) : Bool :=
  rvalueThis || V.copyConstructible

/-- [range.slide.view] synopsis: `base()` returns `base_`. -/
def getBase (v : SlideView α) : List α := v.base

/-- [range.slide.view] synopsis: non-const `begin()`/`end()` require
`!(simple-view<V> && slide-caches-nothing<const V>)`; the const overloads
require `slide-caches-nothing<const V>`. -/
def beginEndConstraint (V : ViewType) (Const : Bool) : Bool :=
  if Const then V.constModels slideCachesNothing
  else !(V.simpleView && V.constModels slideCachesNothing)

/-- [range.slide.view]/3: the value returned by non-const `begin()`:
if `V` models *slide-caches-first*,
`iterator<false>(ranges::begin(base_), ranges::next(ranges::begin(base_), n_ - 1, ranges::end(base_)), n_)`;
otherwise `iterator<false>(ranges::begin(base_), n_)`. -/
def beginValue (c : RangeConcepts) (v : SlideView α) : SlideIterator :=
  if slideCachesFirst c then
    .ctorCached (rbegin v.base) (nextBounded (rbegin v.base) (v.n - 1) (rend v.base)) v.n
  else .ctor (rbegin v.base) v.n

/-- [range.slide.view]/3–4: non-const `begin()`.  When `V` models
*slide-caches-first* the result is cached within the `slide_view` and
reused by subsequent calls (amortized constant time); the second component
is the view after the call. -/
def begin (c : RangeConcepts) (v : SlideView α) : SlideIterator × SlideView α :=
  if slideCachesFirst c then
    match v.cachedBegin with
    | some it => (it, v)
    | none => (beginValue c v, { v with cachedBegin := some (beginValue c v) })
  else (beginValue c v, v)

/-- [range.slide.view]/4: the number of underlying-iterator steps
(`ranges::next` in /3) taken by a call of `begin()`: none on a cache hit. -/
def beginCost (c : RangeConcepts) (v : SlideView α) : Nat :=
  if slideCachesFirst c then
    match v.cachedBegin with
    | some _ => 0
    | none => (nextBounded (rbegin v.base) (v.n - 1) (rend v.base)).toNat
  else 0

/-- [range.slide.view]/5: `begin() const` returns
`iterator<true>(ranges::begin(base_), n_)`. -/
def beginConst (v : SlideView α) : SlideIterator := .ctor (rbegin v.base) v.n

/-- [range.slide.view]/9: `size()`: equivalent to
`auto sz = ranges::distance(base_) - n_ + 1; if (sz < 0) sz = 0;
return to-unsigned-like(sz);`. -/
def size (w : Nat) (v : SlideView α) : Nat :=
  let sz := distance v.base - v.n + 1
  toUnsignedLike w (if sz < 0 then 0 else sz)

/-- [range.slide.view] synopsis: `size()` requires `sized_range<V>`
(resp. `sized_range<const V>`). -/
def sizeConstraint (V : ViewType) (Const : Bool) : Bool := V.models Const (·.sized)

/-- [range.slide.view]/10: `reserve_hint()`: as `size()` with
`ranges::reserve_hint(base_)` (`hint`) cast to the difference type in place
of `ranges::distance(base_)`. -/
def reserveHint (w : Nat) (hint : Int) (v : SlideView α) : Nat :=
  let sz := hint - v.n + 1
  toUnsignedLike w (if sz < 0 then 0 else sz)

/-- [range.slide.view] synopsis: `reserve_hint()` requires
`approximately_sized_range<V>` (resp. of `const V`). -/
def reserveHintConstraint (V : ViewType) (Const : Bool) : Bool :=
  V.models Const (·.approximatelySized)

/-- [range.slide.view]/6: the value returned by non-const `end()`:
* *slide-caches-nothing*:
  `iterator<false>(ranges::begin(base_) + range_difference_t<V>(size()), n_)`;
* otherwise *slide-caches-last*:
  `iterator<false>(ranges::prev(ranges::end(base_), n_ - 1, ranges::begin(base_)), n_)`;
* otherwise `common_range`:
  `iterator<false>(ranges::end(base_), ranges::end(base_), n_)`;
* otherwise `sentinel(ranges::end(base_))`. -/
def endValue (w : Nat) (c : RangeConcepts) (v : SlideView α) :
    EndResult SlideIterator SlideSentinel :=
  if slideCachesNothing c then .iterator (.ctor (rbegin v.base + (size w v : Int)) v.n)
  else if slideCachesLast c then
    .iterator (.ctor (prevBounded (rend v.base) (v.n - 1) (rbegin v.base)) v.n)
  else if c.common then .iterator (.ctorCached (rend v.base) (rend v.base) v.n)
  else .sentinel { end_ := rend v.base }

/-- [range.slide.view]/6–7: non-const `end()`.  When `V` models
*slide-caches-last* the result is cached within the `slide_view` for use on
subsequent calls. -/
def end_ (w : Nat) (c : RangeConcepts) (v : SlideView α) :
    EndResult SlideIterator SlideSentinel × SlideView α :=
  if slideCachesLast c then
    match v.cachedEnd with
    | some it => (.iterator it, v)
    | none =>
      match endValue w c v with
      | .iterator it => (.iterator it, { v with cachedEnd := some it })
      | r => (r, v)
  else (endValue w c v, v)

/-- [range.slide.view]/8: `end() const` returns
`begin() + range_difference_t<const V>(size())`
(using [range.slide.iterator]/14, /26: `current_ + x`). -/
def endConst (w : Nat) (v : SlideView α) : SlideIterator :=
  { beginConst v with current := (beginConst v).current + (size w v : Int) }

/-! ### Consequences -/

/-- [range.slide.view]/4: after a call of `begin()` on a
*slide-caches-first* view, a second call returns the same iterator, leaves
the view unchanged, and performs no underlying-iterator steps. -/
theorem begin_cached (c : RangeConcepts) (v : SlideView α) (h : slideCachesFirst c = true) :
    begin c (begin c v).2 = ((begin c v).1, (begin c v).2) ∧ beginCost c (begin c v).2 = 0 := by
  unfold begin beginCost
  simp only [h, ↓reduceIte]
  cases hc : v.cachedBegin <;> simp [hc]

/-- [range.slide.view]/4: the cache is unobservable: provided any cached
value was produced by `begin()` itself, `begin()` returns the value of /3. -/
theorem begin_fst (c : RangeConcepts) (v : SlideView α)
    (hinv : ∀ it, v.cachedBegin = some it → it = beginValue c v) :
    (begin c v).1 = beginValue c v := by
  unfold begin
  split
  · cases hc : v.cachedBegin with
    | none => rfl
    | some it => exact hinv it hc
  · rfl

/-- [range.slide.view]/7: a second call of `end()` on a *slide-caches-last*
view returns the same result and leaves the view unchanged. -/
theorem end_cached (w : Nat) (c : RangeConcepts) (v : SlideView α)
    (h : slideCachesLast c = true) :
    end_ w c (end_ w c v).2 = ((end_ w c v).1, (end_ w c v).2) := by
  have hn : slideCachesNothing c = false := by
    unfold slideCachesLast at h; cases hh : slideCachesNothing c <;> simp_all
  unfold end_ endValue
  simp only [h, hn, ↓reduceIte, Bool.false_eq_true]
  cases hc : v.cachedEnd <;> simp [hc]

/-- [range.slide.view]/9: for a representable size, `size()` is
`max(distance - n + 1, 0)`, the number of windows of
[range.slide.overview]/1. -/
theorem size_eq (w : Nat) (v : SlideView α) (hn : 0 < v.n)
    (hw : (v.base.length : Int) < 2 ^ w) :
    size w v = (slide v.n.toNat v.base).length := by
  rw [slide_length]
  show toUnsignedLike w (if distance v.base - v.n + 1 < 0 then 0
    else distance v.base - v.n + 1) = _
  unfold distance
  have h1 : 0 ≤ (if (v.base.length : Int) - v.n + 1 < 0 then 0
      else (v.base.length : Int) - v.n + 1) := by split <;> omega
  have h2 : (if (v.base.length : Int) - v.n + 1 < 0 then 0
      else (v.base.length : Int) - v.n + 1) < 2 ^ w := by split <;> omega
  generalize hs : (if (v.base.length : Int) - v.n + 1 < 0 then 0
      else (v.base.length : Int) - v.n + 1) = s at h1 h2 ⊢
  have h3 := toUnsignedLike_of_nonneg h1 h2
  have h4 : s = max 0 ((v.base.length : Int) - v.n + 1) := by rw [← hs]; split <;> omega
  omega

end SlideView

/-! ## [range.slide.iterator] -/

namespace SlideIterator

/-- [range.slide.iterator] synopsis: `iterator_category` is
`input_iterator_tag`. -/
def iteratorCategory : IterTag := .input

/-- [range.slide.iterator]/1: `iterator_concept` is
`random_access_iterator_tag` if *Base* models `random_access_range`,
otherwise `bidirectional_iterator_tag` if it models `bidirectional_range`,
otherwise `forward_iterator_tag`. -/
def iteratorConcept (base : RangeConcepts) : IterTag := iteratorConceptRAB base

/-- [range.slide.iterator]/2: the outcome of a non-const member function of
*iterator*: normal completion with the new value, or exit via an exception
thrown by an underlying-iterator operation, after which the iterator has a
singular value ([iterator.requirements.general]). -/
inductive MutResult where
  | completed (it : SlideIterator)
  | threwSingular
  deriving Repr, DecidableEq

/-- [range.slide.iterator]/2: run a non-const member whose underlying
operations exit via an exception iff `thrown`; in that case the iterator
acquires a singular value instead of the specified postcondition. -/
def runMutating (thrown : Bool) (f : Checked SlideIterator) : Checked MutResult :=
  f.map fun it => if thrown then .threwSingular else .completed it

/-- [range.slide.iterator] synopsis: the converting constructor requires
`Const && convertible_to<iterator_t<V>, iterator_t<Base>>`. -/
def convConstraint (V : ViewType) (Const : Bool) : Bool := Const && V.iterConvertibleToConst

/-- [range.slide.iterator]/5: `iterator(iterator<!Const> i)` initializes
`current_` with `std::move(i.current_)` and `n_` with `i.n_`.  (Note:
`iterator<true>` can only be formed when *Base* models
*slide-caches-nothing*, so `last_ele_` is not present.) -/
def ofNonConst (i : SlideIterator) : SlideIterator := { current := i.current, n := i.n }

/-- [range.slide.iterator]/5 note: `iterator<true>` is only formed (by
`begin() const`/`end() const`, which require `slide-caches-nothing<const V>`)
for a *Base* that does not model *slide-caches-first*. -/
theorem const_not_cachesFirst (V : ViewType)
    (h : SlideView.beginEndConstraint V true = true) :
    ∃ c, V.constSelf = some c ∧ slideCachesFirst c = false := by
  unfold SlideView.beginEndConstraint ViewType.constModels at h
  cases hc : V.constSelf with
  | none => simp [hc] at h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simp only [hc, ↓reduceIte] at h
    have h' : slideCachesNothing c = true := by simpa using h
    simp [slideCachesFirst, h']

/-- [range.slide.iterator]/6: `operator*() const` returns
`views::counted(current_, n_)`. -/
def deref (it : SlideIterator) : Subrange := counted it.current it.n

/-- An underlying iterator at position `p` of a range of `len` elements is
incrementable ([iterator.concept.winc]): it is not past-the-end. -/
def Incrementable (len : Int) (p : Int) : Prop := 0 ≤ p ∧ p < len

/-- [range.slide.iterator]/7: incrementability of a position is decidable. -/
instance (len p : Int) : Decidable (Incrementable len p) := by
  unfold Incrementable; exact inferInstance

/-- An underlying iterator at position `p` is decrementable
([iterator.concept.bidir]): it is not `begin`. -/
def Decrementable (len : Int) (p : Int) : Prop := 0 < p ∧ p ≤ len

/-- [range.slide.iterator]/10: decrementability of a position is decidable. -/
instance (len p : Int) : Decidable (Decrementable len p) := by
  unfold Decrementable; exact inferInstance

/-- `i + x` has well-defined behavior for an underlying random-access
iterator ([random.access.iterators]): the result stays within
`[begin, end]`. -/
def Advanceable (len : Int) (p x : Int) : Prop := 0 ≤ p + x ∧ p + x ≤ len

/-- [range.slide.iterator]/13, /16: well-definedness of `i + x` is decidable. -/
instance (len p x : Int) : Decidable (Advanceable len p x) := by
  unfold Advanceable; exact inferInstance

/-- "`current_` and `last_ele_` (if present)" satisfy `P`. -/
def Both (P : Int → Prop) (it : SlideIterator) : Prop :=
  P it.current ∧ ∀ e, it.lastEle = some e → P e

/-- [range.slide.iterator]/7–17: the "`current_` and `last_ele_` (if present)" conditions are decidable. -/
instance (P : Int → Prop) [DecidablePred P] (it : SlideIterator) : Decidable (Both P it) := by
  unfold Both
  cases it.lastEle with
  | none => exact decidable_of_iff (P it.current) (by simp)
  | some e => exact decidable_of_iff (P it.current ∧ P e) (by simp)

/-- Apply `f` to `current_` and to `last_ele_` (if present). -/
def mapBoth (f : Int → Int) (it : SlideIterator) : SlideIterator :=
  { it with current := f it.current, lastEle := it.lastEle.map f }

/-- [range.slide.iterator]/7–9: `operator++()`.  *Preconditions:*
`current_` and `last_ele_` (if present) are incrementable.
*Postconditions:* each is equal to `ranges::next(i)` for its old value `i`.
*Returns:* `*this`.  `len` is the size of the underlying range. -/
def inc (len : Int) (it : SlideIterator) : Checked SlideIterator :=
  expects (Both (Incrementable len) it) (pure (mapBoth (· + 1) it))

/-- [range.slide.iterator] synopsis: `operator--` requires
`bidirectional_range<Base>`. -/
def bidirectionalConstraint (base : RangeConcepts) : Bool := base.bidirectional

/-- [range.slide.iterator]/10–12: `operator--()`.  *Preconditions:*
`current_` and `last_ele_` (if present) are decrementable.
*Postconditions:* each is equal to `ranges::prev(i)`.  *Returns:* `*this`. -/
def dec (len : Int) (it : SlideIterator) : Checked SlideIterator :=
  expects (Both (Decrementable len) it) (pure (mapBoth (· - 1) it))

/-- [range.slide.iterator] synopsis: `+=`, `-=`, `[]`, `<`, `>`, `<=`, `>=`,
`+`, `-` (with a difference) require `random_access_range<Base>`. -/
def randomAccessConstraint (base : RangeConcepts) : Bool := base.randomAccess

/-- [range.slide.iterator]/13–15: `operator+=(difference_type x)`.
*Preconditions:* `current_ + x` and `last_ele_ + x` (if present) have
well-defined behavior.  *Postconditions:* each is equal to `i + x`.
*Returns:* `*this`. -/
def addAssign (len : Int) (it : SlideIterator) (x : Int) : Checked SlideIterator :=
  expects (Both (Advanceable len · x) it) (pure (mapBoth (· + x) it))

/-- [range.slide.iterator]/16–18: `operator-=(difference_type x)`.
*Preconditions:* `current_ - x` and `last_ele_ - x` (if present) have
well-defined behavior.  *Postconditions:* each is equal to `i - x`.
*Returns:* `*this`. -/
def subAssign (len : Int) (it : SlideIterator) (x : Int) : Checked SlideIterator :=
  expects (Both (Advanceable len · (-x)) it) (pure (mapBoth (· - x) it))

/-- [range.slide.iterator]/19: `operator[](difference_type n) const`:
equivalent to `return views::counted(current_ + n, n_);`. -/
def index (it : SlideIterator) (n : Int) : Subrange := counted (it.current + n) it.n

/-- [range.slide.iterator]/20: `operator==(x, y)`: if `last_ele_` is
present, `x.last_ele_ == y.last_ele_`; otherwise `x.current_ == y.current_`. -/
def eq (x y : SlideIterator) : Bool :=
  match x.lastEle, y.lastEle with
  | some a, some b => a == b
  | _, _ => x.current == y.current

/-- [range.slide.iterator]/21: `operator<(x, y)` returns
`x.current_ < y.current_`. -/
def lt (x y : SlideIterator) : Bool := decide (x.current < y.current)

/-- [range.slide.iterator]/22: `operator>(x, y)`: equivalent to `return y < x;`. -/
def gt (x y : SlideIterator) : Bool := lt y x

/-- [range.slide.iterator]/23: `operator<=(x, y)`: equivalent to
`return !(y < x);`. -/
def le (x y : SlideIterator) : Bool := !lt y x

/-- [range.slide.iterator]/24: `operator>=(x, y)`: equivalent to
`return !(x < y);`. -/
def ge (x y : SlideIterator) : Bool := !lt x y

/-- [range.slide.iterator] synopsis: `operator<=>` requires
`random_access_range<Base> && three_way_comparable<iterator_t<Base>>`. -/
def threeWayConstraint (base : RangeConcepts) : Bool :=
  base.randomAccess && base.threeWayComparableIter

/-- [range.slide.iterator]/25: `operator<=>(x, y)` returns
`x.current_ <=> y.current_`. -/
def threeWay (x y : SlideIterator) : Ordering := compare x.current y.current

/-- [range.slide.iterator]/26: `operator+(i, n)` and `operator+(n, i)`:
equivalent to `auto r = i; r += n; return r;`. -/
def add (len : Int) (i : SlideIterator) (n : Int) : Checked SlideIterator := addAssign len i n

/-- [range.slide.iterator]/27: `operator-(i, n)`: equivalent to
`auto r = i; r -= n; return r;`. -/
def sub (len : Int) (i : SlideIterator) (n : Int) : Checked SlideIterator := subAssign len i n

/-- [range.slide.iterator] synopsis: `operator-(x, y)` requires
`sized_sentinel_for<iterator_t<Base>, iterator_t<Base>>`. -/
def diffConstraint (base : RangeConcepts) : Bool := base.sizedIter

/-- [range.slide.iterator]/28: `operator-(x, y)`: if `last_ele_` is present,
`x.last_ele_ - y.last_ele_`; otherwise `x.current_ - y.current_`. -/
def diff (x y : SlideIterator) : Int :=
  match x.lastEle, y.lastEle with
  | some a, some b => a - b
  | _, _ => x.current - y.current

/-! ### Consequences -/

/-- [range.slide.iterator]/8: postcondition of `++`. -/
theorem inc_post {len : Int} {it it' : SlideIterator} (h : inc len it = .ok it') :
    it'.current = it.current + 1 ∧ it'.lastEle = it.lastEle.map (· + 1) ∧ it'.n = it.n := by
  have hp := expects_ok h
  rw [inc, expects, ite_eq_left_of_eq_true _ _ (eq_true hp)] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

/-- [range.slide.iterator]/8, /11: `--` undoes `++`. -/
theorem dec_inc {len : Int} {it it' : SlideIterator} (h : inc len it = .ok it') :
    dec len it' = .ok it := by
  have hp := expects_ok h
  rw [inc, expects, ite_eq_left_of_eq_true _ _ (eq_true hp)] at h
  cases h
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hq : Both (Decrementable len) (mapBoth (· + 1) it) := by
    refine ⟨⟨by show 0 < it.current + 1; omega, by show it.current + 1 ≤ len; omega⟩, ?_⟩
    intro e he
    simp only [mapBoth, Option.map_eq_some_iff] at he
    obtain ⟨a, ha, rfl⟩ := he
    have := h3 a ha
    unfold Incrementable at this; unfold Decrementable; omega
  rw [dec, expects, ite_eq_left_of_eq_true _ _ (eq_true hq)]
  show Except.ok _ = Except.ok _
  congr 1
  cases it with
  | mk c l n =>
    cases l <;> simp [mapBoth, Int.add_sub_cancel]

/-- [range.slide.iterator]/14, /17: `-= x` is `+= -x`. -/
theorem subAssign_eq (len : Int) (it : SlideIterator) (x : Int) :
    subAssign len it x = addAssign len it (-x) := by
  unfold subAssign addAssign
  have : (fun (i : Int) => i - x) = (fun i => i + -x) := by funext i; omega
  rw [this]

/-- The invariant maintained by the operations of [range.slide.iterator]
when `last_ele_` is present: `last_ele_` is `n_ - 1` past `current_`, or
both are clamped at the end (`begin()` of a short range, and `end()` of a
common range, [range.slide.view]/3, /6). -/
def Coupled (len : Int) (it : SlideIterator) : Prop :=
  ∀ e, it.lastEle = some e → e = min (it.current + (it.n - 1)) len

/-- [range.slide.view]/3: `begin()` establishes the invariant. -/
theorem beginValue_coupled (c : RangeConcepts) (v : SlideView α) (hn : 0 < v.n) :
    Coupled (rend v.base) (SlideView.beginValue c v) := by
  intro e he
  unfold SlideView.beginValue at he ⊢
  split at he
  · rename_i h
    simp only [h, ↓reduceIte, ctorCached, Option.some.injEq] at he ⊢
    subst he
    have h0 : 0 ≤ v.n - 1 := by omega
    simp only [nextBounded, advanceBounded, h0, ↓reduceIte, rbegin, rend]
    omega
  · simp [ctor] at he

/-- [range.slide.iterator]/20–21: for iterators into the same view that
satisfy the invariant and are dereferenceable, `==` (which compares
`last_ele_` when present) agrees with comparing `current_`. -/
theorem eq_iff_current {len : Int} {x y : SlideIterator} (hn : x.n = y.n)
    (hx : Coupled len x) (hy : Coupled len y)
    (hxd : x.current + (x.n - 1) ≤ len) (hyd : y.current + (y.n - 1) ≤ len) :
    eq x y = (x.current == y.current) := by
  unfold eq
  cases hxl : x.lastEle with
  | none => rfl
  | some a =>
    cases hyl : y.lastEle with
    | none => rfl
    | some b =>
      have ha := hx a hxl
      have hb := hy b hyl
      show (a == b) = (x.current == y.current)
      by_cases h : x.current = y.current
      · have : a = b := by omega
        simp [h, this]
      · have : a ≠ b := by omega
        rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

/-- [range.slide.iterator]/28: under the same hypotheses `x - y` is the
difference of the `current_` members. -/
theorem diff_eq_current {len : Int} {x y : SlideIterator} (hn : x.n = y.n)
    (hx : Coupled len x) (hy : Coupled len y)
    (hxd : x.current + (x.n - 1) ≤ len) (hyd : y.current + (y.n - 1) ≤ len) :
    diff x y = x.current - y.current := by
  unfold diff
  cases hxl : x.lastEle with
  | none => rfl
  | some a =>
    cases hyl : y.lastEle with
    | none => rfl
    | some b =>
      have ha := hx a hxl
      have hb := hy b hyl
      show a - b = _
      omega

end SlideIterator

/-! ## [range.slide.sentinel] -/

namespace SlideSentinel

/-- [range.slide.sentinel]/2: `sentinel(sentinel_t<V> end)` initializes
`end_` with `end`. -/
def ctor (e : Int) : SlideSentinel := { end_ := e }

/-- [range.slide.sentinel]/1 (note) and [range.slide.view]/6: `end()`
returns a *sentinel* only when `slide-caches-first<V>` is `true`. -/
theorem only_cachesFirst (w : Nat) (c : RangeConcepts) (v : SlideView α) (s : SlideSentinel)
    (h : SlideView.endValue w c v = .sentinel s) : slideCachesFirst c = true := by
  unfold SlideView.endValue at h
  unfold slideCachesFirst
  split at h
  · cases h
  · split at h
    · cases h
    · simp_all

/-- [range.slide.sentinel]/3: `operator==(x, y)` returns
`x.last_ele_ == y.end_`.  `last_ele_` is present because *sentinel* is only
used with *slide-caches-first*; `none` records a call outside that contract. -/
def eq (x : SlideIterator) (y : SlideSentinel) : Option Bool := x.lastEle.map (· == y.end_)

/-- [range.slide.sentinel] synopsis: both `operator-` overloads require
`sized_sentinel_for<sentinel_t<V>, iterator_t<V>>`. -/
def diffConstraint (V : ViewType) : Bool := V.self.sizedSentinel

/-- [range.slide.sentinel]/4: `operator-(x, y)` returns
`x.last_ele_ - y.end_`. -/
def iterMinus (x : SlideIterator) (y : SlideSentinel) : Option Int := x.lastEle.map (· - y.end_)

/-- [range.slide.sentinel]/5: `operator-(y, x)` returns
`y.end_ - x.last_ele_`. -/
def minusIter (y : SlideSentinel) (x : SlideIterator) : Option Int := x.lastEle.map (y.end_ - ·)

/-- [range.slide.sentinel]/4–5: the two differences are negatives of each
other. -/
theorem minusIter_neg (x : SlideIterator) (y : SlideSentinel) :
    minusIter y x = (iterMinus x y).map (- ·) := by
  unfold minusIter iterMinus
  cases x.lastEle with
  | none => rfl
  | some a => show some (y.end_ - a) = some (-(a - y.end_)); congr 1; omega

end SlideSentinel

/-! ## Driving the iterator protocol -/

namespace SlideView

/-- Does the iterator compare equal to the result of `end()`
([range.slide.iterator]/20, [range.slide.sentinel]/3)? -/
def atEnd (it : SlideIterator) : EndResult SlideIterator SlideSentinel → Checked Bool
  | .iterator e => pure (it.eq e)
  | .sentinel s => match SlideSentinel.eq it s with
    | some b => pure b
    | none => .error .undefined
  | .defaultSentinel => .error .undefined

/-- The range-based `for` loop over a `slide_view` ([stmt.ranged]). -/
def collect (l : List α) (e : EndResult SlideIterator SlideSentinel) :
    Nat → SlideIterator → Checked (List (List α))
  | 0, _ => pure []
  | fuel + 1, it => do
    if ← atEnd it e then pure []
    else
      let it' ← it.inc l.length
      let rest ← collect l e fuel it'
      pure (it.deref.elems l :: rest)

/-- Construct the view for a base modelling `c`, call `begin()` and `end()`,
and run the loop; `w` is the width of the size type. -/
def traverse (c : RangeConcepts) (base : List α) (n : Int) : Checked (List (List α)) := do
  let v ← ctor base n
  let (b, v) := begin c v
  let (e, _) := end_ 64 c v
  collect base e (base.length + 1) b

/-- Concepts of a `vector` (random access, common, sized): *slide-caches-nothing*. -/
def vectorConcepts : RangeConcepts :=
  { forward := true, bidirectional := true, randomAccess := true, common := true, sized := true,
    approximatelySized := true, sizedSentinel := true, sizedIter := true,
    threeWayComparableIter := true, indirectlySwappable := true }

/-- Concepts of a `list` (bidirectional, common): *slide-caches-last*. -/
def listConcepts : RangeConcepts :=
  { vectorConcepts with randomAccess := false, sizedIter := false, sizedSentinel := false,
                        threeWayComparableIter := false }

/-- Concepts of a `forward_list` (forward, common): *slide-caches-first*. -/
def forwardListConcepts : RangeConcepts :=
  { listConcepts with bidirectional := false, sized := false, approximatelySized := false }

/-- Concepts of a non-common forward range: *slide-caches-first* with a
*sentinel*. -/
def forwardSentinelConcepts : RangeConcepts := { forwardListConcepts with common := false }

example : slideCachesNothing vectorConcepts ∧ slideCachesLast listConcepts ∧
    slideCachesFirst forwardListConcepts ∧ slideCachesFirst forwardSentinelConcepts := by decide

/-- [range.slide.overview]/2 example, executed through the iterator protocol
for each of the four `end()` cases of [range.slide.view]/6. -/
example : ∀ c ∈ [vectorConcepts, listConcepts, forwardListConcepts, forwardSentinelConcepts],
    (traverse c [1, 2, 3, 4] 2).toOption = some [[1, 2], [2, 3], [3, 4]] := by decide

#guard [vectorConcepts, listConcepts, forwardListConcepts, forwardSentinelConcepts].all fun c =>
  [0, 1, 2, 3, 6, 7].all fun len => [1, 2, 3, 5].all fun n =>
    (traverse c (List.range len) n).toOption = some (slide n.toNat (List.range len))

/-- [range.slide.overview]/1: fewer than `N` elements: empty, in every case. -/
example : ∀ c ∈ [vectorConcepts, listConcepts, forwardListConcepts, forwardSentinelConcepts],
    (traverse c [1, 2] 3).toOption = some [] := by decide

/-- [range.slide.view]/1: `n > 0` is a precondition. -/
example : traverse vectorConcepts [1, 2] 0 = .error .undefined := rfl

/-- Random-access operations on `{1,2,3,4} | views::slide(2)`. -/
example :
    let v : SlideView Nat := { base := [1, 2, 3, 4], n := 2 }
    let b := beginConst v
    (b.index 2).elems v.base = [3, 4] ∧ endConst 64 v = { current := 3, n := 2 } ∧
    (endConst 64 v).diff b = 3 ∧ size 64 v = 3 ∧ b.lt (endConst 64 v) ∧
    (b.add 4 2).toOption = some { current := 2, n := 2 } ∧
    ((b.add 4 2).bind (·.sub 4 1)).toOption = some { current := 1, n := 2 } ∧
    b.threeWay (endConst 64 v) = .lt := by decide

end SlideView

end CppStd.Ranges.Part07
