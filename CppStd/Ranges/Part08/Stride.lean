import CppStd.Ranges.Part08.Basic

/-!
# [range.stride] Stride view

Abstract state: a `stride_view<V>` is its underlying sequence `base_` and
the stride `stride_`; an iterator is the offset `current_` of the underlying
iterator, the offset `end_` of the underlying sentinel, `stride_` and
`missing_`.
-/

namespace CppStd.Ranges.Part08

/-! ## [range.stride.view] -/

/-- [range.stride.view] synopsis: the exposition-only data members `base_`
and `stride_` of `stride_view<V>`.  [range.stride.overview]/1: the view
presents `base_`, advancing over `stride_` elements at a time. -/
structure StrideView (α : Type) where
  /-- `V base_`. -/
  base : List α
  /-- `range_difference_t<V> stride_`. -/
  stride : Int
  deriving Repr, DecidableEq

/-- [range.stride.iterator] synopsis: the exposition-only data members of
`stride_view<V>::iterator<Const>`; the default member initializers give
`stride_ = 0` and `missing_ = 0`. -/
structure StrideIterator where
  /-- `iterator_t<Base> current_`. -/
  current : Int := 0
  /-- `sentinel_t<Base> end_`. -/
  end_ : Int := 0
  /-- `range_difference_t<Base> stride_ = 0`. -/
  stride : Int := 0
  /-- `range_difference_t<Base> missing_ = 0`. -/
  missing : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace StrideView

variable {α : Type}

/-- [range.stride.view]/1 *Preconditions*: `stride > 0` is `true`. -/
def ctorPre (stride : Int) : Prop := stride > 0

instance (stride : Int) : Decidable (ctorPre stride) := inferInstanceAs (Decidable (stride > 0))

/-- [range.stride.view]/1: violating the precondition of the constructor is
undefined behavior ([structure.specifications]). -/
def ctorBehavior (stride : Int) : BehaviorClass :=
  if ctorPre stride then .defined else .undefined

/-- [range.stride.view]/2 *Effects*: initializes `base_` with
`std::move(base)` and `stride_` with `stride`. -/
def ctor (base : List α) (stride : Int) : StrideView α := ⟨base, stride⟩

/-- [range.stride.overview]/2: `views::stride(E, N)` is
expression-equivalent to `stride_view(E, N)`; with the deduction guide
`stride_view(R&&, range_difference_t<R>) -> stride_view<views::all_t<R>>`
the base is `views::all(E)`, which presents the same sequence. -/
def viewsStride (e : List α) (n : Int) : StrideView α := ctor e n

/-- [range.stride.view] synopsis: `base() const &` returns a copy of
`base_`; `base() &&` returns `std::move(base_)` — the same sequence. -/
def getBase (v : StrideView α) : List α := v.base

/-- [range.stride.view]/3 *Returns*: `stride_`. -/
def getStride (v : StrideView α) : Int := v.stride

/-- [range.iter.op.distance]: `ranges::distance(base_)`. -/
def distance (v : StrideView α) : Int := v.base.length

/-- [range.stride.iterator]/3 *Effects* of the exposition-only constructor
`iterator(Parent* parent, iterator_t<Base> current, difference missing = 0)`:
`current_ = current`, `end_ = ranges::end(parent->base_)`,
`stride_ = parent->stride_`, `missing_ = missing`. -/
def mkIterator (parent : StrideView α) (current : Int) (missing : Int := 0) : StrideIterator :=
  { current := current, end_ := parent.distance, stride := parent.stride, missing := missing }

/-- [range.stride.view] synopsis: `begin()` (both overloads) returns
`iterator<Const>(this, ranges::begin(base_))`. -/
def begin (v : StrideView α) : StrideIterator := v.mkIterator 0

/-- [range.stride.view] synopsis: the result of `end()` is either an
iterator or `default_sentinel`. -/
inductive End where
  | iterator (it : StrideIterator)
  | sentinel (s : DefaultSentinel)
  deriving Repr, DecidableEq

/-- [range.stride.view] synopsis, `end()`: the value
`(stride_ - ranges::distance(base_) % stride_) % stride_` of `missing`
(C++ `%` truncates, [expr.mul]). -/
def endMissing (v : StrideView α) : Int :=
  (v.stride - v.distance.tmod v.stride).tmod v.stride

/-- [range.stride.view] synopsis, `end()` (both overloads; `c` is the
concepts of `V`, respectively `const V`):
* `common_range && sized_range && forward_range`: an iterator at
  `ranges::end(base_)` with the computed `missing`;
* otherwise `common_range && !bidirectional_range`: an iterator at
  `ranges::end(base_)` with `missing = 0`;
* otherwise `default_sentinel`. -/
def end_ (v : StrideView α) (c : RangeConcepts) : End :=
  if c.common && c.sized && c.forward then
    .iterator (v.mkIterator v.distance v.endMissing)
  else if c.common && !c.bidirectional then
    .iterator (v.mkIterator v.distance)
  else
    .sentinel .defaultSentinel

/-- [range.stride.view]/4 *Effects*: `size()` is equivalent to
`return to-unsigned-like(div-ceil(ranges::distance(base_), stride_));`. -/
def size (v : StrideView α) : Nat := toUnsignedLike (divCeil v.distance v.stride)

/-- [range.stride.view]/5 *Effects*: `reserve_hint()` is equivalent to
`auto s = static_cast<range_difference_t<...>>(ranges::reserve_hint(base_));
return to-unsigned-like(div-ceil(s, stride_));` where `hint` is the value of
`ranges::reserve_hint(base_)` ([range.prim.size.hint]). -/
def reserveHint (v : StrideView α) (hint : Nat) : Nat :=
  toUnsignedLike (divCeil (hint : Int) v.stride)

/-- [range.stride.view]/4–5: when the underlying range is sized, its
`reserve_hint` is its size ([range.prim.size.hint]) and the two members
agree. -/
theorem reserveHint_of_sized (v : StrideView α) : v.reserveHint v.base.length = v.size := rfl

/-- [range.stride.view] synopsis: the members of `stride_view<V>` that carry
a *requires-clause*. -/
inductive Member where
  | baseConstRef | baseRvalue | stride
  | beginNonConst | beginConst | endNonConst | endConst
  | sizeNonConst | sizeConst | reserveHintNonConst | reserveHintConst
  deriving Repr, DecidableEq

/-- [range.stride.view] synopsis: the *requires-clause* of each member,
evaluated for a view type `V`. -/
def Member.available (V : ViewType) : Member → Bool
  | .baseConstRef => V.copyConstructible
  | .baseRvalue => true
  | .stride => true
  | .beginNonConst | .endNonConst => !V.simple
  | .beginConst | .endConst => V.const?.isSome
  | .sizeNonConst => V.nonConst.sized
  | .sizeConst => (V.const?.map (·.sized)).getD false
  | .reserveHintNonConst => V.nonConst.approximatelySized
  | .reserveHintConst => (V.const?.map (·.approximatelySized)).getD false

/-- [range.stride.view] synopsis: `template<input_range V> requires view<V>`
— the constraints on the template argument (`isView` is `view<V>`,
[range.view]). -/
def classConstraints (V : ViewType) (isView : Bool) : Bool := V.nonConst.input && isView

/-- [range.stride.view] synopsis, `end()`: for a non-negative size and a
positive stride, `missing` is exactly what must be added to the size of the
base to reach the next multiple of the stride:
`distance + missing = stride * div-ceil(distance, stride)`. -/
theorem distance_add_endMissing (v : StrideView α) (hs : 0 < v.stride) :
    v.distance + v.endMissing = v.stride * divCeil v.distance v.stride := by
  have hn : (0 : Int) ≤ v.distance := by simp [distance]
  unfold endMissing divCeil
  generalize v.distance = d at *
  generalize v.stride = s at *
  have h1 := Int.tdiv_eq_ediv_of_nonneg (b := s) hn
  have h2 := Int.tmod_eq_emod_of_nonneg (b := s) hn
  have h3 := Int.mul_ediv_add_emod d s
  have h4 := Int.emod_nonneg d (Int.ne_of_gt hs)
  have h5 := Int.emod_lt_of_pos d hs
  rw [h1, h2]
  generalize d / s = q at *
  generalize d % s = r at *
  subst h3
  by_cases hr : r = 0
  · subst hr
    simp
  · have hpos : (0 : Int) ≤ s - r := by omega
    have : (s - r).tmod s = s - r := by
      rw [Int.tmod_eq_emod_of_nonneg hpos]
      exact Int.emod_eq_of_lt hpos (by omega)
    simp only [ne_eq, hr, not_false_eq_true, ite_true, this]
    rw [Int.mul_add, Int.mul_one]; omega

end StrideView

/-! ## [range.stride.iterator] -/

namespace StrideIterator

/-- [range.stride.iterator]/1: `iterator_concept` as a function of the
concepts modeled by `Base`. -/
def iteratorConcept (base : RangeConcepts) : IteratorTag :=
  if base.randomAccess then .randomAccess
  else if base.bidirectional then .bidirectional
  else if base.forward then .forward
  else .input

/-- [range.stride.iterator]/2: `iterator_category` is declared iff `Base`
models `forward_range`; then it is `random_access_iterator_tag` if
`C = iterator_traits<iterator_t<Base>>::iterator_category` models
`derived_from<random_access_iterator_tag>`, and `C` otherwise. -/
def iteratorCategory (base : RangeConcepts) : Option IteratorTag :=
  if base.forward then
    some (if base.category.derivedFrom .randomAccess then .randomAccess else base.category)
  else none

/-- [range.stride.iterator]/2: `iterator_category` is declared if and only
if `Base` models `forward_range`. -/
theorem iteratorCategory_isSome (base : RangeConcepts) :
    (iteratorCategory base).isSome = base.forward := by
  unfold iteratorCategory; cases base.forward <;> simp

/-- [range.stride.iterator]/2: the category is never `contiguous`. -/
theorem iteratorCategory_ne_contiguous (base : RangeConcepts) :
    iteratorCategory base ≠ some .contiguous := by
  unfold iteratorCategory
  cases base.forward <;> cases hc : base.category <;> simp [IteratorTag.derivedFrom, IteratorTag.rank]

/-- [range.stride.iterator]/1: for consistent concepts, the iterator
concept is at least `forward` exactly when `Base` is a forward range. -/
theorem iteratorConcept_input_iff (base : RangeConcepts) (h : base.Consistent) :
    iteratorConcept base = .input ↔ base.forward = false := by
  unfold iteratorConcept
  constructor
  · intro hi
    cases hr : base.randomAccess <;> cases hb : base.bidirectional <;>
      cases hf : base.forward <;> simp_all
  · intro hf
    have hb : base.bidirectional = false := by
      cases hb : base.bidirectional
      · rfl
      · have := h.bidirectional_forward hb; simp_all
    have hr : base.randomAccess = false := by
      cases hr : base.randomAccess
      · rfl
      · have := h.randomAccess_bidirectional hr; simp_all
    simp [hf, hb, hr]

/-- [range.stride.iterator] synopsis: `difference_type` is
`range_difference_t<Base>` and `value_type` is `range_value_t<Base>`: the
iterator's associated types are those of the underlying range. -/
structure AssociatedTypes where
  differenceType : QualType
  valueType : QualType
  iteratorConcept : IteratorTag
  iteratorCategory : Option IteratorTag

/-- [range.stride.iterator] synopsis and /1–2: the associated types of
`iterator<Const>` given those of `Base`. -/
def associatedTypes (base : RangeConcepts) (rangeDifferenceT rangeValueT : QualType) :
    AssociatedTypes :=
  { differenceType := rangeDifferenceT, valueType := rangeValueT,
    iteratorConcept := iteratorConcept base, iteratorCategory := iteratorCategory base }

/-- [range.stride.iterator]/4 *Effects* of the converting constructor
`iterator(iterator<!Const> i)`: initializes each member from the
corresponding member of `i`. -/
def ofNonConst (i : StrideIterator) : StrideIterator :=
  { current := i.current, end_ := i.end_, stride := i.stride, missing := i.missing }

/-- [range.stride.iterator]/4: the conversion preserves the abstract
value. -/
theorem ofNonConst_eq (i : StrideIterator) : ofNonConst i = i := rfl

/-- [range.stride.iterator]/5–6 *Returns*: `base()` returns `current_`
(moved from, or by const reference). -/
def base (i : StrideIterator) : Int := i.current

/-- [range.stride.iterator] synopsis: `operator*() const { return *current_; }`
(`none`: `current_` is not dereferenceable). -/
def deref {α : Type} (l : List α) (i : StrideIterator) : Option α := derefAt l i.current

/-- [range.stride.iterator]/7 *Preconditions* of `operator++`:
`current_ != end_` is `true`. -/
def incPre (i : StrideIterator) : Prop := i.current ≠ i.end_

instance (i : StrideIterator) : Decidable i.incPre := inferInstanceAs (Decidable (_ ≠ _))

/-- [range.stride.iterator]/8 *Effects* of `operator++()`:
`missing_ = ranges::advance(current_, stride_, end_); return *this;`.
/9: `operator++(int)` is equivalent to `++*this`. -/
def inc (i : StrideIterator) : StrideIterator :=
  let r := advanceBounded i.current i.stride i.end_
  { i with current := r.1, missing := r.2 }

/-- [range.stride.iterator]/7: behavior of `++i`. -/
def incBehavior (i : StrideIterator) : BehaviorClass :=
  if i.incPre then .defined else .undefined

/-- [range.stride.iterator]/10 *Effects* of `operator--()`:
`ranges::advance(current_, missing_ - stride_); missing_ = 0; return *this;`. -/
def dec (i : StrideIterator) : StrideIterator :=
  { i with current := advance i.current (i.missing - i.stride), missing := 0 }

/-- [range.stride.iterator]/11 *Preconditions* of `operator+=`: if `n` is
positive, `ranges::distance(current_, end_) > stride_ * (n - 1)`. -/
def addAssignPre (i : StrideIterator) (n : Int) : Prop :=
  0 < n → i.end_ - i.current > i.stride * (n - 1)

instance (i : StrideIterator) (n : Int) : Decidable (i.addAssignPre n) :=
  inferInstanceAs (Decidable (_ → _))

/-- [range.stride.iterator]/12 *Effects* of `operator+=(n)`:
```
if (n > 0) {
  ranges::advance(current_, stride_ * (n - 1));
  missing_ = ranges::advance(current_, stride_, end_);
} else if (n < 0) {
  ranges::advance(current_, stride_ * n + missing_);
  missing_ = 0;
}
return *this;
``` -/
def addAssign (i : StrideIterator) (n : Int) : StrideIterator :=
  if 0 < n then
    let c := advance i.current (i.stride * (n - 1))
    let r := advanceBounded c i.stride i.end_
    { i with current := r.1, missing := r.2 }
  else if n < 0 then
    { i with current := advance i.current (i.stride * n + i.missing), missing := 0 }
  else i

/-- [range.stride.iterator]/13 *Effects*: `operator-=(x)` is equivalent to
`return *this += -x;`. -/
def subAssign (i : StrideIterator) (x : Int) : StrideIterator := i.addAssign (-x)

/-- [range.stride.iterator]/14 *Returns*: `x == default_sentinel` is
`x.current_ == x.end_`. -/
def eqSentinel (x : StrideIterator) : Bool := x.current == x.end_

/-- [range.stride.iterator]/15 *Returns*: `x.current_ == y.current_`. -/
def eq (x y : StrideIterator) : Bool := x.current == y.current

/-- [range.stride.iterator]/16 *Returns*: `x.current_ < y.current_`. -/
def lt (x y : StrideIterator) : Bool := decide (x.current < y.current)

/-- [range.stride.iterator]/17 *Effects*: `x > y` is `return y < x;`. -/
def gt (x y : StrideIterator) : Bool := lt y x

/-- [range.stride.iterator]/18 *Effects*: `x <= y` is `return !(y < x);`. -/
def le (x y : StrideIterator) : Bool := !lt y x

/-- [range.stride.iterator]/19 *Effects*: `x >= y` is `return !(x < y);`. -/
def ge (x y : StrideIterator) : Bool := !lt x y

/-- [range.stride.iterator]/20 *Returns*: `x.current_ <=> y.current_`. -/
def cmp (x y : StrideIterator) : Ordering := compare x.current y.current

/-- [range.stride.iterator]/21 *Effects* of `i + n` and `n + i`:
`auto r = i; r += n; return r;`. -/
def plus (i : StrideIterator) (n : Int) : StrideIterator := i.addAssign n

/-- [range.stride.iterator]/22 *Effects* of `i - n`:
`auto r = i; r -= n; return r;`. -/
def minus (i : StrideIterator) (n : Int) : StrideIterator := i.subAssign n

/-- [range.stride.iterator] synopsis:
`operator[](n) const { return *(*this + n); }`. -/
def subscript {α : Type} (l : List α) (i : StrideIterator) (n : Int) : Option α :=
  (i.plus n).deref l

/-- [range.stride.iterator]/23 *Returns* of `x - y`: with
`N = x.current_ - y.current_`,
* if `Base` models `forward_range`: `(N + x.missing_ - y.missing_) / x.stride_`;
* otherwise, if `N` is negative: `-div-ceil(-N, x.stride_)`;
* otherwise `div-ceil(N, x.stride_)`. -/
def diff (baseForward : Bool) (x y : StrideIterator) : Int :=
  let N := x.current - y.current
  if baseForward then (N + x.missing - y.missing).tdiv x.stride
  else if N < 0 then -divCeil (-N) x.stride
  else divCeil N x.stride

/-- [range.stride.iterator]/24 *Returns* of `default_sentinel - x`:
`div-ceil(x.end_ - x.current_, x.stride_)`. -/
def sentinelMinus (x : StrideIterator) : Int := divCeil (x.end_ - x.current) x.stride

/-- [range.stride.iterator]/25 *Effects* of `x - default_sentinel`:
`return -(y - x);`. -/
def minusSentinel (x : StrideIterator) : Int := -sentinelMinus x

/-- [range.stride.iterator]/26 *Effects*: `iter_move(i)` is
`return ranges::iter_move(i.current_);` — it denotes the element at
`current_`. -/
def iterMove {α : Type} (l : List α) (i : StrideIterator) : Option α := derefAt l i.current

/-- [range.stride.iterator]/26 (declaration): the exception specification of
`iter_move` is `noexcept(ranges::iter_move(i.current_))`. -/
def iterMoveNoexcept (base : RangeConcepts) : Bool := base.nothrowIterMove

/-- [range.stride.iterator]/27 *Effects*: `iter_swap(x, y)` is
`ranges::iter_swap(x.current_, y.current_);`. -/
def iterSwap {α : Type} (l : List α) (x y : StrideIterator) : Option (List α) :=
  iterSwapAt l x.current y.current

/-- [range.stride.iterator]/27 (declaration): the exception specification of
`iter_swap` is `noexcept(ranges::iter_swap(x.current_, y.current_))`. -/
def iterSwapNoexcept (base : RangeConcepts) : Bool := base.nothrowIterSwap

/-- [range.stride.iterator] synopsis: the members of `iterator<Const>` that
carry a *requires-clause*. -/
inductive Member where
  | defaultCtor | convertingCtor | postIncReturningIterator | dec | postDec
  | addAssign | subAssign | subscript
  | eqSentinel | eqIterator | lt | gt | le | ge | threeWay
  | plus | minus | diffIterator | diffSentinel | iterMove | iterSwap
  deriving Repr, DecidableEq

/-- [range.stride.iterator] synopsis: the *requires-clause* of each member
of `iterator<Const>` for view type `V`; `none` if `Base` is not a range. -/
def Member.available (V : ViewType) (Const : Bool) (m : Member) : Option Bool :=
  (V.maybeConst Const).map fun b =>
    match m with
    | .defaultCtor => b.iterDefaultInitializable
    | .convertingCtor => Const && V.iterConvertibleToConst && V.sentConvertibleToConst
    | .postIncReturningIterator => b.forward
    | .dec | .postDec => b.bidirectional
    | .addAssign | .subAssign | .subscript => b.randomAccess
    | .eqSentinel => true
    | .eqIterator => b.iterEqualityComparable
    | .lt | .gt | .le | .ge => b.randomAccess
    | .threeWay => b.randomAccess && b.iterThreeWayComparable
    | .plus | .minus => b.randomAccess
    | .diffIterator => b.sizedIterator
    | .diffSentinel => b.sizedSentinel
    | .iterMove => true
    | .iterSwap => b.indirectlySwappable

/-! ### Derived properties -/

/-- [range.stride.iterator]/8: after `++`, the underlying iterator has moved
by `stride_ - missing_`. -/
theorem inc_current (i : StrideIterator) :
    i.inc.current = i.current + (i.stride - i.inc.missing) := by
  simp only [inc, advanceBounded]; omega

/-- [range.stride.iterator]/8: `++` never moves past `end_`, and the new
`missing_` lies in `[0, stride_)`, when the precondition /7 and the class
invariants (`stride_ > 0`, `current_ ≤ end_`) hold. -/
theorem inc_bounds (i : StrideIterator) (hs : 0 < i.stride) (hc : i.current < i.end_) :
    i.inc.current ≤ i.end_ ∧ 0 ≤ i.inc.missing ∧ i.inc.missing < i.stride := by
  have h0 : (0 : Int) ≤ i.stride := by omega
  simp only [inc, advanceBounded, h0, ↓reduceIte, Int.min_def]
  split <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- [range.stride.iterator]/8, /10: `--` undoes `++` (for an iterator whose
`missing_` is zero, i.e. any iterator not at the end). -/
theorem dec_inc (i : StrideIterator) (hm : i.missing = 0) : i.inc.dec = i := by
  cases i with
  | mk c e s m =>
    simp only at hm; subst hm
    simp only [inc, dec, advance, advanceBounded, mk.injEq, and_true]
    omega

/-- [range.stride.iterator]/12: `i += 1` has the effect of `++i`. -/
theorem addAssign_one (i : StrideIterator) : i.addAssign 1 = i.inc := by
  simp [addAssign, inc, advance]

/-- [range.stride.iterator]/12: `i += 0` leaves `i` unchanged. -/
theorem addAssign_zero (i : StrideIterator) : i.addAssign 0 = i := by
  simp [addAssign]

/-- [range.stride.iterator]/12: `i += -1` has the effect of `--i`. -/
theorem addAssign_neg_one (i : StrideIterator) : i.addAssign (-1) = i.dec := by
  simp only [addAssign, dec, advance]
  simp
  omega

/-- [range.stride.iterator]/11: the precondition of `+=` holds vacuously
for non-positive `n` (the note: the effects then imply a precondition). -/
theorem addAssignPre_of_nonpos (i : StrideIterator) (n : Int) (h : n ≤ 0) : i.addAssignPre n := by
  intro hn; omega

/-- [range.stride.iterator]/17: `x > y` iff `y.current_ < x.current_`. -/
theorem gt_iff (x y : StrideIterator) : gt x y = true ↔ y.current < x.current := by
  simp [gt, lt]

/-- [range.stride.iterator]/18: `x <= y` iff `x.current_ ≤ y.current_`. -/
theorem le_iff (x y : StrideIterator) : le x y = true ↔ x.current ≤ y.current := by
  simp [le, lt]

/-- [range.stride.iterator]/19: `x >= y` iff `y.current_ ≤ x.current_`. -/
theorem ge_iff (x y : StrideIterator) : ge x y = true ↔ y.current ≤ x.current := by
  simp [ge, lt]

/-- [range.stride.iterator]/16–19: the relational operators form a total
order on `current_`: exactly one of `x < y`, `x == y`, `x > y` holds. -/
theorem trichotomy (x y : StrideIterator) :
    (lt x y = true ∧ eq x y = false ∧ gt x y = false) ∨
    (lt x y = false ∧ eq x y = true ∧ gt x y = false) ∨
    (lt x y = false ∧ eq x y = false ∧ gt x y = true) := by
  simp only [lt, eq, gt, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
  omega

/-- [range.stride.iterator]/24–25: `(x - default_sentinel)` is the negation
of `(default_sentinel - x)`. -/
theorem minusSentinel_add_sentinelMinus (x : StrideIterator) :
    x.minusSentinel + x.sentinelMinus = 0 := by
  simp only [minusSentinel]; omega

/-- [range.stride.iterator]/14, /24: an iterator that equals
`default_sentinel` is at distance zero from it. -/
theorem sentinelMinus_of_eqSentinel (x : StrideIterator) (h : x.eqSentinel = true) :
    x.sentinelMinus = 0 := by
  simp only [eqSentinel, beq_iff_eq] at h
  simp [sentinelMinus, h, divCeil]

end StrideIterator

/-! ## Traversal and the example of [range.stride.overview]/3 -/

namespace StrideView

variable {α : Type}

/-- [range.stride.overview]/1: the elements presented by the view from
iterator `it` on: dereference, `++`, until `it == default_sentinel`
(`fuel` bounds the number of steps). -/
def elementsFrom (v : StrideView α) : Nat → StrideIterator → List α
  | 0, _ => []
  | fuel + 1, it =>
    if it.eqSentinel then []
    else match it.deref v.base with
      | some a => a :: elementsFrom v fuel it.inc
      | none => []

/-- [range.stride.overview]/1: the sequence of elements of the view. -/
def toList (v : StrideView α) : List α := v.elementsFrom v.base.length v.begin

/-- [range.stride.iterator]/10: the elements obtained by walking backwards
from iterator `it` with `--` for `n` steps (what `views::reverse` yields
when started at `end()`). -/
def elementsBackFrom (v : StrideView α) : Nat → StrideIterator → List α
  | 0, _ => []
  | n + 1, it =>
    match it.dec.deref v.base with
    | some a => a :: elementsBackFrom v n it.dec
    | none => []

/-- [range.stride.overview]/3: `input | views::reverse` for a common, sized,
bidirectional base: walk back from `end()`. -/
def toListReversed (v : StrideView α) : List α :=
  v.elementsBackFrom v.size (v.mkIterator v.distance v.endMissing)

end StrideView

/-- [range.stride.overview]/3 example: `views::iota(0, 12)`. -/
def iota0to12 : List Int := (List.range 12).map Int.ofNat

/-- [range.stride.overview]/3 example: `views::iota(0, 12) | views::stride(3)`
prints `0 3 6 9`. -/
example : (StrideView.viewsStride iota0to12 3).toList = [0, 3, 6, 9] := by decide

/-- [range.stride.overview]/3 example: `input | views::reverse` prints
`9 6 3 0`. -/
example : (StrideView.viewsStride iota0to12 3).toListReversed = [9, 6, 3, 0] := by decide

#guard (StrideView.viewsStride iota0to12 3).size == 4
#guard (StrideView.viewsStride iota0to12 5).toList == [0, 5, 10]
#guard (StrideView.viewsStride iota0to12 5).toListReversed == [10, 5, 0]
#guard (StrideView.viewsStride iota0to12 5).size == 3
#guard (StrideView.viewsStride iota0to12 5).endMissing == 3
#guard (StrideView.viewsStride iota0to12 5).reserveHint 12 == 3
#guard StrideView.ctorBehavior 0 == .undefined
#guard StrideView.ctorBehavior 3 == .defined
-- [range.stride.view] `end()`: the three branches.
#guard (StrideView.viewsStride iota0to12 5).end_ { common := true, sized := true, forward := true }
  == .iterator { current := 12, end_ := 12, stride := 5, missing := 3 }
#guard (StrideView.viewsStride iota0to12 5).end_ { common := true }
  == .iterator { current := 12, end_ := 12, stride := 5, missing := 0 }
#guard (StrideView.viewsStride iota0to12 5).end_ { common := true, forward := true, bidirectional := true }
  == .sentinel .defaultSentinel
-- [range.stride.iterator]/12, /21–25 on `iota(0,12) | stride(5)`.
#guard ((StrideView.viewsStride iota0to12 5).begin.plus 2).current == 10
#guard ((StrideView.viewsStride iota0to12 5).begin.plus 3)
  == { current := 12, end_ := 12, stride := 5, missing := 3 }
#guard (((StrideView.viewsStride iota0to12 5).begin.plus 3).minus 2).current == 5
#guard StrideIterator.diff true ((StrideView.viewsStride iota0to12 5).begin.plus 3)
  (StrideView.viewsStride iota0to12 5).begin == 3
#guard StrideIterator.diff false ((StrideView.viewsStride iota0to12 5).begin.plus 3)
  (StrideView.viewsStride iota0to12 5).begin == 3
#guard StrideIterator.diff false (StrideView.viewsStride iota0to12 5).begin
  ((StrideView.viewsStride iota0to12 5).begin.plus 3) == -3
#guard (StrideView.viewsStride iota0to12 5).begin.sentinelMinus == 3
#guard (StrideView.viewsStride iota0to12 5).begin.minusSentinel == -3
#guard StrideIterator.subscript iota0to12 (StrideView.viewsStride iota0to12 5).begin 2 == some 10
#guard StrideIterator.iteratorCategory { forward := true, category := .contiguous } == some .randomAccess
#guard StrideIterator.iteratorCategory { forward := true, category := .bidirectional } == some .bidirectional
#guard StrideIterator.iteratorCategory {} == none

end CppStd.Ranges.Part08
