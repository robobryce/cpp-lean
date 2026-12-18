import CppStd.Ranges.Part08.Basic

/-!
# [range.cartesian] Cartesian product view

Abstract state: a `cartesian_product_view<First, Vs...>` is the tuple
`bases_` of its underlying sequences (modeled as a non-empty list of
sequences over one element type; the heterogeneity of the tuple plays no
role in any rule of the subclause).  An iterator is the tuple `current_` of
offsets of the underlying iterators; its `parent_` pointer is modeled by
passing the sizes of the parent's bases to each operation.
-/

namespace CppStd.Ranges.Part08

/-! ## [range.cartesian.view]: exposition-only concepts -/

/-- [range.cartesian.view] synopsis: `cartesian-product-is-random-access`
for `maybe-const<Const, First>`, `maybe-const<Const, Vs>...`:
`random_access_range<First> && ... && (random_access_range<Vs> && sized_range<Vs>)`. -/
def cartesianProductIsRandomAccess (first : RangeConcepts) (vs : List RangeConcepts) : Bool :=
  first.randomAccess && vs.all fun v => v.randomAccess && v.sized

/-- [range.cartesian.view] synopsis: `cartesian-product-common-arg<R>`:
`common_range<R> || (sized_range<R> && random_access_range<R>)`. -/
def cartesianProductCommonArg (r : RangeConcepts) : Bool :=
  r.common || (r.sized && r.randomAccess)

/-- [range.cartesian.view] synopsis: `cartesian-product-is-bidirectional`:
`bidirectional_range<First> && ... &&
 (bidirectional_range<Vs> && cartesian-product-common-arg<Vs>)`. -/
def cartesianProductIsBidirectional (first : RangeConcepts) (vs : List RangeConcepts) : Bool :=
  first.bidirectional && vs.all fun v => v.bidirectional && cartesianProductCommonArg v

/-- [range.cartesian.view] synopsis: `cartesian-product-is-common<First, ...>`:
`cartesian-product-common-arg<First>`. -/
def cartesianProductIsCommon (first : RangeConcepts) (_vs : List RangeConcepts) : Bool :=
  cartesianProductCommonArg first

/-- [range.cartesian.view] synopsis: `cartesian-product-is-sized<Vs...>`:
`(sized_range<Vs> && ...)` over all the ranges. -/
def cartesianProductIsSized (all : List RangeConcepts) : Bool := all.all (·.sized)

/-- [range.cartesian.view] synopsis: the template template argument
`FirstSent` of `cartesian-is-sized-sentinel`: `iterator_t` or
`sentinel_t`. -/
inductive FirstSent where
  | iteratorT | sentinelT
  deriving Repr, DecidableEq

/-- [range.cartesian.view] synopsis: `cartesian-is-sized-sentinel`:
`sized_sentinel_for<FirstSent<First>, iterator_t<First>> && ... &&
 (sized_range<Vs> && sized_sentinel_for<iterator_t<Vs>, iterator_t<Vs>>)`. -/
def cartesianIsSizedSentinel (fs : FirstSent) (first : RangeConcepts)
    (vs : List RangeConcepts) : Bool :=
  (match fs with | .iteratorT => first.sizedIterator | .sentinelT => first.sizedSentinel) &&
  vs.all fun v => v.sized && v.sizedIterator

/-- [range.adaptor.helpers]: `all-random-access<Const, Views...>`:
`(random_access_range<maybe-const<Const, Views>> && ...)`. -/
def allRandomAccess (all : List RangeConcepts) : Bool := all.all (·.randomAccess)

/-- [range.cartesian.view] synopsis: `cartesian-common-arg-end(r)`:
`ranges::end(r)` if `common_range<R>`, else
`ranges::begin(r) + ranges::distance(r)`; as an offset into `r`. -/
def cartesianCommonArgEnd {α : Type} (c : RangeConcepts) (r : List α) : Int :=
  if c.common then (r.length : Int) else advance 0 (r.length : Int)

/-- [range.cartesian.view] synopsis: both branches of
`cartesian-common-arg-end` denote the past-the-end position. -/
theorem cartesianCommonArgEnd_eq {α : Type} (c : RangeConcepts) (r : List α) :
    cartesianCommonArgEnd c r = r.length := by
  unfold cartesianCommonArgEnd advance; split <;> simp

/-- [range.cartesian.view] synopsis, [range.refinements]: a random-access
product is a bidirectional product (for consistent underlying ranges). -/
theorem cartesianProductIsBidirectional_of_randomAccess (first : RangeConcepts)
    (vs : List RangeConcepts) (hf : first.Consistent) (hvs : ∀ v ∈ vs, v.Consistent)
    (h : cartesianProductIsRandomAccess first vs = true) :
    cartesianProductIsBidirectional first vs = true := by
  simp only [cartesianProductIsRandomAccess, cartesianProductIsBidirectional,
    cartesianProductCommonArg, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at *
  refine ⟨hf.randomAccess_bidirectional h.1, fun v hv => ?_⟩
  have := h.2 v hv
  exact ⟨(hvs v hv).randomAccess_bidirectional this.1, Or.inr ⟨this.2, this.1⟩⟩

/-- [range.utility.helpers]: `maybe-const<Const, ·>` applied to the pack
`First, Vs...`; `none` if some `const` type is not a range. -/
def maybeConstPack (Const : Bool) (First : ViewType) (Vs : List ViewType) :
    Option (RangeConcepts × List RangeConcepts) :=
  match First.maybeConst Const, Vs.mapM (·.maybeConst Const) with
  | some f, some vs => some (f, vs)
  | _, _ => none

/-! ## Implementation-defined types -/

/-- [range.cartesian.view]/7 and [range.cartesian.iterator]/2: the
implementation-defined unsigned-integer-like return type of `size()` and
signed-integer-like `difference_type`, described by their widths
([iterator.concept.winc]). -/
structure CartesianImpl where
  /-- Width of the return type of `cartesian_product_view::size`. -/
  sizeWidth : Nat
  /-- Width (including the sign bit) of `iterator::difference_type`. -/
  differenceWidth : Nat
  differenceWidth_pos : 0 < differenceWidth

namespace CartesianImpl

/-- [iterator.concept.winc]: values representable by the
unsigned-integer-like return type of `size()`. -/
def sizeRepresentable (I : CartesianImpl) (p : Nat) : Prop := p < 2 ^ I.sizeWidth

instance (I : CartesianImpl) (p : Nat) : Decidable (I.sizeRepresentable p) :=
  inferInstanceAs (Decidable (_ < _))

/-- [iterator.concept.winc]: values representable by the
signed-integer-like `difference_type`. -/
def differenceRepresentable (I : CartesianImpl) (d : Int) : Prop :=
  -(2 ^ (I.differenceWidth - 1) : Int) ≤ d ∧ d < 2 ^ (I.differenceWidth - 1)

instance (I : CartesianImpl) (d : Int) : Decidable (I.differenceRepresentable d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [range.cartesian.view]/8 *Recommended practice*: the return type of
`size()` should be the smallest unsigned-integer-like type sufficiently wide
to store the product of the maximum sizes of all the underlying ranges, if
such a type exists.  `available w` says an unsigned-integer-like type of
width `w` exists; `maxSizes` are the maximum sizes. -/
def SizeTypeRecommended (I : CartesianImpl) (available : Nat → Prop) (maxSizes : List Nat) :
    Prop :=
  let p := maxSizes.foldl (· * ·) 1
  (∃ w, available w ∧ p < 2 ^ w) →
    available I.sizeWidth ∧ p < 2 ^ I.sizeWidth ∧
      ∀ w, available w → p < 2 ^ w → I.sizeWidth ≤ w

/-- [range.cartesian.iterator]/3 *Recommended practice*: `difference_type`
should be the smallest signed-integer-like type sufficiently wide to store
the product of the maximum sizes of all underlying ranges, if such a type
exists. -/
def DifferenceTypeRecommended (I : CartesianImpl) (available : Nat → Prop)
    (maxSizes : List Nat) : Prop :=
  let p := maxSizes.foldl (· * ·) 1
  (∃ w, available w ∧ 0 < w ∧ p < 2 ^ (w - 1)) →
    available I.differenceWidth ∧ p < 2 ^ (I.differenceWidth - 1) ∧
      ∀ w, available w → 0 < w → p < 2 ^ (w - 1) → I.differenceWidth ≤ w

end CartesianImpl

/-! ## [range.cartesian.view] -/

/-- [range.cartesian.view] synopsis: the exposition-only member
`tuple<First, Vs...> bases_`.  [range.cartesian.overview]/1: any non-zero
number of ranges. -/
structure CartesianProductView (α : Type) where
  /-- `std::get<0>(bases_)`. -/
  first : List α
  /-- `std::get<N>(bases_)` for `1 ≤ N ≤ sizeof...(Vs)`. -/
  rest : List (List α)
  deriving Repr, DecidableEq

/-- [range.cartesian.iterator] synopsis: the exposition-only member
`current_`, a tuple of underlying iterators (as offsets). -/
structure CartesianIterator where
  current : List Int
  deriving Repr, DecidableEq, Inhabited

namespace CartesianProductView

variable {α : Type}

/-- [range.cartesian.view]/1 *Effects*: initializes `bases_` with
`std::move(first_base), std::move(bases)...`. -/
def ctor (firstBase : List α) (bases : List (List α)) : CartesianProductView α :=
  ⟨firstBase, bases⟩

/-- [range.cartesian.view]: the tuple `bases_` as a list. -/
def bases (v : CartesianProductView α) : List (List α) := v.first :: v.rest

/-- [range.prim.size]: `ranges::size` of each element of `bases_`. -/
def sizes (v : CartesianProductView α) : List Int := v.bases.map fun b => (b.length : Int)

/-- [range.cartesian.view]/2–3 *Effects* of `begin()` (both overloads):
`return iterator<Const>(*this, tuple-transform(ranges::begin, bases_));`. -/
def begin (v : CartesianProductView α) : CartesianIterator := ⟨v.bases.map fun _ => 0⟩

/-- [range.cartesian.view]/4: *is-empty* is `true` if `ranges::empty(rng)`
is `true` for any `rng` among the underlying ranges except the first
one. -/
def isEmpty (v : CartesianProductView α) : Bool := v.rest.any (·.isEmpty)

/-- [range.cartesian.view]/4: `begin-or-first-end(rng)` for the first
underlying range:
`is-empty ? ranges::begin(rng) : cartesian-common-arg-end(rng)`. -/
def firstBeginOrEnd (v : CartesianProductView α) (firstConcepts : RangeConcepts) : Int :=
  if v.isEmpty then 0 else cartesianCommonArgEnd firstConcepts v.first

/-- [range.cartesian.view]/5 *Effects* of the iterator-returning `end()`
overloads: `iterator<is-const> it(*this, tuple-transform(
[](auto& rng){ return begin-or-first-end(rng); }, bases_)); return it;` —
`begin-or-first-end` is `ranges::begin(rng)` for every range but the
first. -/
def endIterator (v : CartesianProductView α) (firstConcepts : RangeConcepts) :
    CartesianIterator :=
  ⟨v.firstBeginOrEnd firstConcepts :: v.rest.map fun _ => 0⟩

/-- [range.cartesian.view]/6 *Returns* of
`default_sentinel_t end() const noexcept`: `default_sentinel`. -/
def endSentinel (_v : CartesianProductView α) : DefaultSentinel := .defaultSentinel

/-- [range.cartesian.view]/9: `p`, the product of the sizes of all the
ranges in `bases_`. -/
def sizeProduct (v : CartesianProductView α) : Nat :=
  (v.bases.map (·.length)).foldl (· * ·) 1

/-- [range.cartesian.view]/10 *Preconditions* of `size()`: `p` can be
represented by the (implementation-defined, /7) return type. -/
def sizePre (I : CartesianImpl) (v : CartesianProductView α) : Prop :=
  I.sizeRepresentable v.sizeProduct

instance (I : CartesianImpl) (v : CartesianProductView α) : Decidable (sizePre I v) :=
  inferInstanceAs (Decidable (I.sizeRepresentable _))

/-- [range.cartesian.view]/10–11: `size()` returns `p`; undefined behavior
(`none`) if `p` is not representable in the return type. -/
def size (I : CartesianImpl) (v : CartesianProductView α) : Option Nat :=
  if sizePre I v then some v.sizeProduct else none

/-- [range.cartesian.view]/7, /11: the value returned by `size()` is
representable in the implementation-defined return type and equals `p`. -/
theorem size_spec (I : CartesianImpl) (v : CartesianProductView α) (n : Nat)
    (h : size I v = some n) : n = v.sizeProduct ∧ n < 2 ^ I.sizeWidth := by
  unfold size at h
  split at h
  · rename_i hp; cases h; exact ⟨rfl, hp⟩
  · cases h

/-- [range.cartesian.view] synopsis: the members of
`cartesian_product_view` that carry a *requires-clause*. -/
inductive Member where
  | beginNonConst | beginConst | endNonConst | endConst | endSentinel
  | sizeNonConst | sizeConst
  deriving Repr, DecidableEq

/-- [range.cartesian.view] synopsis: the *requires-clause* of each
member. -/
def Member.available (First : ViewType) (Vs : List ViewType) : Member → Bool
  | .beginNonConst => !First.simple || Vs.any (!·.simple)
  | .beginConst => First.const?.isSome && Vs.all (·.const?.isSome)
  | .endNonConst =>
    (!First.simple || Vs.any (!·.simple)) &&
      cartesianProductIsCommon First.nonConst (Vs.map (·.nonConst))
  | .endConst =>
    match maybeConstPack true First Vs with
    | some (f, vs) => cartesianProductIsCommon f vs
    | none => false
  | .endSentinel => true
  | .sizeNonConst => cartesianProductIsSized (First.nonConst :: Vs.map (·.nonConst))
  | .sizeConst =>
    match maybeConstPack true First Vs with
    | some (f, vs) => cartesianProductIsSized (f :: vs)
    | none => false

/-- [range.cartesian.view] synopsis:
`template<input_range First, forward_range... Vs>
 requires (view<First> && ... && view<Vs>)`; the Boolean paired with each
type is `view<·>` ([range.view]). -/
def classConstraints (First : ViewType × Bool) (Vs : List (ViewType × Bool)) : Bool :=
  First.1.nonConst.input && First.2 && Vs.all fun v => v.1.nonConst.forward && v.2

end CartesianProductView

/-- [range.cartesian.overview]/2: what `views::cartesian_product(Es...)` is
expression-equivalent to. -/
inductive CartesianProductCall (E : Type) where
  /-- `views::single(tuple())`, if `Es` is an empty pack. -/
  | singleOfEmptyTuple
  /-- `cartesian_product_view<views::all_t<decltype((Es))>...>(Es...)`. -/
  | cartesianProductView (first : E) (rest : List E)
  deriving Repr, DecidableEq

/-- [range.cartesian.overview]/2: the customization point object
`views::cartesian_product`. -/
def viewsCartesianProduct {E : Type} : List E → CartesianProductCall E
  | [] => .singleOfEmptyTuple
  | e :: es => .cartesianProductView e es

/-! ## [range.cartesian.iterator] -/

namespace CartesianIterator

/-- [range.cartesian.iterator]/1: `iterator_concept`, as a function of the
concepts of `maybe-const<Const, First>` and `maybe-const<Const, Vs>...`. -/
def iteratorConcept (first : RangeConcepts) (vs : List RangeConcepts) : IteratorTag :=
  if cartesianProductIsRandomAccess first vs then .randomAccess
  else if cartesianProductIsBidirectional first vs then .bidirectional
  else if first.forward then .forward
  else .input

/-- [range.cartesian.iterator] synopsis:
`using iterator_category = input_iterator_tag;`. -/
def iteratorCategory : IteratorTag := .input

/-- [range.cartesian.iterator]/1: the concept is never `contiguous`. -/
theorem iteratorConcept_ne_contiguous (first : RangeConcepts) (vs : List RangeConcepts) :
    iteratorConcept first vs ≠ .contiguous := by
  unfold iteratorConcept; repeat' split
  all_goals simp

/-- [range.cartesian.iterator] synopsis: `value_type` and `reference` are
`tuple`s of the `range_value_t` / `range_reference_t` of each underlying
range (given here as lists of component types). -/
structure AssociatedTypes where
  valueTypes : List QualType
  referenceTypes : List QualType
  iteratorConcept : IteratorTag
  iteratorCategory : IteratorTag
  /-- /2: width of the implementation-defined signed-integer-like
  `difference_type`. -/
  differenceWidth : Nat

/-- [range.cartesian.iterator] synopsis, /1–2: the associated types of
`iterator<Const>`. -/
def associatedTypes (I : CartesianImpl) (first : RangeConcepts) (vs : List RangeConcepts)
    (rangeValueTs rangeReferenceTs : List QualType) : AssociatedTypes :=
  { valueTypes := rangeValueTs, referenceTypes := rangeReferenceTs,
    iteratorConcept := iteratorConcept first vs, iteratorCategory := iteratorCategory,
    differenceWidth := I.differenceWidth }

/-- [range.cartesian.iterator]/4 *Effects* of `next<N>()`:
```
auto& it = std::get<N>(current_);
++it;
if constexpr (N > 0) {
  if (it == ranges::end(std::get<N>(parent_->bases_))) {
    it = ranges::begin(std::get<N>(parent_->bases_));
    next<N - 1>();
  }
}
```
`sizes` are the sizes of `parent_->bases_`. -/
def nextAt (sizes : List Int) (cur : List Int) : Nat → List Int
  | 0 => cur.set 0 (cur.getD 0 0 + 1)
  | N + 1 =>
    let it := cur.getD (N + 1) 0 + 1
    if it = sizes.getD (N + 1) 0 then nextAt sizes (cur.set (N + 1) 0) N
    else cur.set (N + 1) it

/-- [range.cartesian.iterator]/5 *Effects* of `prev<N>()`:
```
auto& it = std::get<N>(current_);
if constexpr (N > 0) {
  if (it == ranges::begin(std::get<N>(parent_->bases_))) {
    it = cartesian-common-arg-end(std::get<N>(parent_->bases_));
    prev<N - 1>();
  }
}
--it;
``` -/
def prevAt (sizes : List Int) (cur : List Int) : Nat → List Int
  | 0 => cur.set 0 (cur.getD 0 0 - 1)
  | N + 1 =>
    if cur.getD (N + 1) 0 = 0 then
      let cur' := prevAt sizes (cur.set (N + 1) (sizes.getD (N + 1) 0)) N
      cur'.set (N + 1) (cur'.getD (N + 1) 0 - 1)
    else cur.set (N + 1) (cur.getD (N + 1) 0 - 1)

/-- [range.cartesian.iterator]/4: `next()` with the default template
argument `N = sizeof...(Vs)`. -/
def next (sizes : List Int) (i : CartesianIterator) : CartesianIterator :=
  ⟨nextAt sizes i.current (i.current.length - 1)⟩

/-- [range.cartesian.iterator]/5: `prev()` with the default template
argument `N = sizeof...(Vs)`. -/
def prev (sizes : List Int) (i : CartesianIterator) : CartesianIterator :=
  ⟨prevAt sizes i.current (i.current.length - 1)⟩

/-- [range.cartesian.iterator]/6: `scaled-size(N)`: the product of
`ranges::size(std::get<N>(parent_->bases_))` and `scaled-size(N + 1)` if
`N ≤ sizeof...(Vs)`, otherwise `1`. -/
def scaledSize (sizes : List Int) (N : Nat) : Int := (sizes.drop N).foldr (· * ·) 1

/-- [range.cartesian.iterator]/6: `scaled-distance(N)`: the product of
`std::get<N>(current_) - std::get<N>(t)` and `scaled-size(N + 1)`. -/
def scaledDistance (sizes cur t : List Int) (N : Nat) : Int :=
  (cur.getD N 0 - t.getD N 0) * scaledSize sizes (N + 1)

/-- [range.cartesian.iterator]/6: `scaled-sum`: the sum of
`scaled-distance(N)` for every integer `0 ≤ N ≤ sizeof...(Vs)`. -/
def scaledSum (sizes cur t : List Int) : Int :=
  ((List.range sizes.length).map (scaledDistance sizes cur t)).foldr (· + ·) 0

/-- [range.cartesian.iterator]/7 *Preconditions* of `distance-from(t)`:
`scaled-sum` can be represented by `difference_type`. -/
def distanceFromPre (I : CartesianImpl) (sizes : List Int) (i : CartesianIterator)
    (t : List Int) : Prop :=
  I.differenceRepresentable (scaledSum sizes i.current t)

instance (I : CartesianImpl) (sizes : List Int) (i : CartesianIterator) (t : List Int) :
    Decidable (distanceFromPre I sizes i t) :=
  inferInstanceAs (Decidable (I.differenceRepresentable _))

/-- [range.cartesian.iterator]/8 *Returns* of `distance-from(t)`:
`scaled-sum`. -/
def distanceFrom (sizes : List Int) (i : CartesianIterator) (t : List Int) : Int :=
  scaledSum sizes i.current t

/-- [range.cartesian.iterator]/9 *Effects* of the exposition-only
constructor `iterator(Parent& parent, tuple<...> current)`: `parent_ =
addressof(parent)` (modeled by the `sizes` argument of the operations) and
`current_ = std::move(current)`. -/
def ofCurrent (current : List Int) : CartesianIterator := ⟨current⟩

/-- [range.cartesian.iterator]/10 *Effects* of the converting constructor
`iterator(iterator<!Const> i)`: `parent_ = i.parent_`,
`current_ = std::move(i.current_)`. -/
def ofNonConst (i : CartesianIterator) : CartesianIterator := ⟨i.current⟩

/-- [range.cartesian.iterator]/11 *Effects* of `operator*`:
`return tuple-transform([](auto& i) -> decltype(auto) { return *i; }, current_);`
— `none` if some component is not dereferenceable. -/
def deref {α : Type} (bases : List (List α)) (i : CartesianIterator) : Option (List α) :=
  (bases.zip i.current).mapM fun p => derefAt p.1 p.2

/-- [range.cartesian.iterator]/12 *Effects* of `operator++()`:
`next(); return *this;`.  /13: `operator++(int)` is `++*this`. -/
def inc (sizes : List Int) (i : CartesianIterator) : CartesianIterator := next sizes i

/-- [range.cartesian.iterator]/14 *Effects* of `operator--()`:
`prev(); return *this;`. -/
def dec (sizes : List Int) (i : CartesianIterator) : CartesianIterator := prev sizes i

/-- Apply `f` `n` times. -/
def applyN {β : Type} (f : β → β) : Nat → β → β
  | 0, b => b
  | n + 1, b => applyN f n (f b)

/-- [range.cartesian.iterator]/15: `ret`: if `x > 0`, the value of `*this`
had `next` been called `x` times; otherwise, if `x < 0`, the value of
`*this` had `prev` been called `-x` times; otherwise `orig`.
/17 *Effects* of `operator+=(x)`: sets the value of `*this` to `ret`;
/18 *Returns* `*this`. -/
def addAssign (sizes : List Int) (orig : CartesianIterator) (x : Int) : CartesianIterator :=
  if 0 < x then applyN (next sizes) x.toNat orig
  else if x < 0 then applyN (prev sizes) (-x).toNat orig
  else orig

/-- [range.cartesian.iterator]/29: the tuple `end-tuple`:
`get<0>` is `ranges::end(get<0>(bases_))` and `get<N>` is
`ranges::begin(get<N>(bases_))` for `1 ≤ N ≤ sizeof...(Vs)`. -/
def endTuple (sizes : List Int) : List Int :=
  match sizes with
  | [] => []
  | s :: rest => s :: rest.map fun _ => 0

/-- [range.cartesian.iterator]/16 *Preconditions* of `operator+=(x)`: `x`
is in the range `[ranges::distance(*this, ranges::begin(*parent_)),
ranges::distance(*this, ranges::end(*parent_))]`, where
`ranges::distance(i, s)` is `s - i` ([range.iter.op.distance]). -/
def addAssignPre (sizes : List Int) (i : CartesianIterator) (x : Int) : Prop :=
  -(distanceFrom sizes i (sizes.map fun _ => 0)) ≤ x ∧
    x ≤ -(distanceFrom sizes i (endTuple sizes))

instance (sizes : List Int) (i : CartesianIterator) (x : Int) :
    Decidable (addAssignPre sizes i x) := inferInstanceAs (Decidable (_ ∧ _))

/-- [range.cartesian.iterator]/19 *Complexity* of `operator+=`: constant.
A direct computation of `ret` whose number of arithmetic operations depends
only on `sizeof...(Vs)`, not on `x`: decode the mixed-radix number
`(*this - begin) + x`, the first digit being unbounded. -/
def decodeOrdinal : List Int → Int → List Int
  | [], _ => []
  | _ :: rest, n =>
    let s := rest.foldr (· * ·) 1
    (n / s) :: decodeOrdinal rest (n % s)

/-- [range.cartesian.iterator]/19: constant-time evaluation of
`operator+=`. -/
def addAssignConstant (sizes : List Int) (i : CartesianIterator) (x : Int) : CartesianIterator :=
  ⟨decodeOrdinal sizes (distanceFrom sizes i (sizes.map fun _ => 0) + x)⟩

/-- [range.cartesian.iterator]/20 *Effects* of `operator-=(x)`:
`*this += -x; return *this;`. -/
def subAssign (sizes : List Int) (i : CartesianIterator) (x : Int) : CartesianIterator :=
  addAssign sizes i (-x)

/-- [range.cartesian.iterator]/25 *Effects* of `x + y` (iterator, n):
`return iterator(x) += y;`.  /26: `n + iterator` is `return y + x;`. -/
def plus (sizes : List Int) (x : CartesianIterator) (y : Int) : CartesianIterator :=
  addAssign sizes x y

/-- [range.cartesian.iterator]/27 *Effects* of `x - y` (iterator, n):
`return iterator(x) -= y;`. -/
def minus (sizes : List Int) (x : CartesianIterator) (y : Int) : CartesianIterator :=
  subAssign sizes x y

/-- [range.cartesian.iterator]/21 *Effects* of `operator[](n)`:
`return *((*this) + n);`. -/
def subscript {α : Type} (bases : List (List α)) (i : CartesianIterator) (n : Int) :
    Option (List α) :=
  (plus (bases.map fun b => (b.length : Int)) i n).deref bases

/-- [range.cartesian.iterator]/22 *Effects* of `x == y`:
`return x.current_ == y.current_;`. -/
def eq (x y : CartesianIterator) : Bool := x.current == y.current

/-- [range.cartesian.iterator]/23 *Returns* of `x == default_sentinel`:
`true` if `std::get<i>(x.current_) == ranges::end(std::get<i>(x.parent_->bases_))`
for any integer `0 ≤ i ≤ sizeof...(Vs)`; otherwise `false`. -/
def eqSentinel (sizes : List Int) (x : CartesianIterator) : Bool :=
  (x.current.zip sizes).any fun p => p.1 == p.2

/-- [range.cartesian.iterator]/24 *Effects* of `x <=> y`:
`return x.current_ <=> y.current_;` — lexicographic on the tuple
([tuple.rel]). -/
def cmp (x y : CartesianIterator) : Ordering := lexCompare x.current y.current

/-- [range.cartesian.iterator]/28 *Effects* of `x - y` (two iterators):
`return x.distance-from(y.current_);`. -/
def diff (sizes : List Int) (x y : CartesianIterator) : Int := distanceFrom sizes x y.current

/-- [range.cartesian.iterator]/30 *Effects* of `i - default_sentinel`:
`return i.distance-from(end-tuple);`. -/
def minusSentinel (sizes : List Int) (i : CartesianIterator) : Int :=
  distanceFrom sizes i (endTuple sizes)

/-- [range.cartesian.iterator]/31 *Effects* of `default_sentinel - i`:
`return -(i - s);`. -/
def sentinelMinus (sizes : List Int) (i : CartesianIterator) : Int := -minusSentinel sizes i

/-- [range.cartesian.iterator]/32 *Effects* of `iter_move(i)`:
`return tuple-transform(ranges::iter_move, i.current_);` — the tuple of
elements denoted by the components. -/
def iterMove {α : Type} (bases : List (List α)) (i : CartesianIterator) : Option (List α) :=
  deref bases i

/-- [range.cartesian.iterator]/33 *Remarks*: the exception specification of
`iter_move` is the logical AND of
`noexcept(ranges::iter_move(std::get<N>(i.current_)))` for all `N` and
`is_nothrow_move_constructible_v<range_rvalue_reference_t<maybe-const<Const, T>>>`
for all `T` in `First, Vs...`. -/
def iterMoveNoexcept (all : List RangeConcepts) : Bool :=
  all.all (·.nothrowIterMove) && all.all (·.nothrowMoveConstructibleRvalueRef)

/-- [range.cartesian.iterator]/34 *Effects* of `iter_swap(l, r)`: for every
integer `0 ≤ i ≤ sizeof...(Vs)`, performs
`ranges::iter_swap(std::get<i>(l.current_), std::get<i>(r.current_))`;
the result is the new contents of the underlying sequences. -/
def iterSwap {α : Type} (bases : List (List α)) (l r : CartesianIterator) :
    Option (List (List α)) :=
  (bases.zip (l.current.zip r.current)).mapM fun p => iterSwapAt p.1 p.2.1 p.2.2

/-- [range.cartesian.iterator]/35 *Remarks*: the exception
specification is the logical AND of
`noexcept(ranges::iter_swap(std::get<i>(l.current_), std::get<i>(r.current_)))`
for all `i`. -/
def iterSwapNoexcept (all : List RangeConcepts) : Bool := all.all (·.nothrowIterSwap)

/-- [range.cartesian.iterator] synopsis: the members of `iterator<Const>`
that carry a *requires-clause*. -/
inductive Member where
  | convertingCtor | postIncReturningIterator | dec | postDec
  | addAssign | subAssign | subscript | eqIterator | eqSentinel | threeWay
  | plus | minus | diffIterator | diffSentinel | iterMove | iterSwap
  deriving Repr, DecidableEq

/-- [range.cartesian.iterator] synopsis: the *requires-clause* of each
member, for `Const`, `First`, `Vs...`; `none` if some
`maybe-const<Const, ·>` is not a range. -/
def Member.available (Const : Bool) (First : ViewType) (Vs : List ViewType) (m : Member) :
    Option Bool :=
  (maybeConstPack Const First Vs).map fun (f, vs) =>
    match m with
    | .convertingCtor =>
      Const && First.iterConvertibleToConst && Vs.all (·.iterConvertibleToConst)
    | .postIncReturningIterator => f.forward
    | .dec | .postDec => cartesianProductIsBidirectional f vs
    | .addAssign | .subAssign | .subscript | .plus | .minus =>
      cartesianProductIsRandomAccess f vs
    | .eqIterator => f.iterEqualityComparable
    | .eqSentinel => true
    | .threeWay => allRandomAccess (f :: vs)
    | .diffIterator => cartesianIsSizedSentinel .iteratorT f vs
    | .diffSentinel => cartesianIsSizedSentinel .sentinelT f vs
    | .iterMove => true
    | .iterSwap => (f :: vs).all (·.indirectlySwappable)

/-! ### Derived properties -/

/-- [range.cartesian.iterator]/4: `next<N>` preserves the number of
components of `current_`. -/
theorem nextAt_length (sizes : List Int) (N : Nat) :
    ∀ cur : List Int, (nextAt sizes cur N).length = cur.length := by
  induction N with
  | zero => intro cur; simp [nextAt]
  | succ N ih =>
    intro cur
    simp only [nextAt]
    split
    · rw [ih]; simp
    · simp

/-- [range.cartesian.iterator]/5: `prev<N>` preserves the number of
components of `current_`. -/
theorem prevAt_length (sizes : List Int) (N : Nat) :
    ∀ cur : List Int, (prevAt sizes cur N).length = cur.length := by
  induction N with
  | zero => intro cur; simp [prevAt]
  | succ N ih =>
    intro cur
    simp only [prevAt]
    split
    · simp [ih]
    · simp

/-- [range.cartesian.iterator]/22, /24: `x <=> x` is `equal`, consistent
with `x == x`. -/
theorem cmp_self (x : CartesianIterator) : cmp x x = .eq ∧ eq x x = true := by
  simp [cmp, eq, lexCompare_self]

/-- [range.cartesian.iterator]/30–31: `(default_sentinel - i)` is the
negation of `(i - default_sentinel)`. -/
theorem sentinelMinus_add_minusSentinel (sizes : List Int) (i : CartesianIterator) :
    sentinelMinus sizes i + minusSentinel sizes i = 0 := by
  simp only [sentinelMinus]; omega

/-- [range.cartesian.iterator]/15: `i += 0` is `orig`. -/
theorem addAssign_zero (sizes : List Int) (i : CartesianIterator) : addAssign sizes i 0 = i := by
  simp [addAssign]

/-- [range.cartesian.iterator]/15: `i += 1` is one call of `next`
(`operator++`, /12). -/
theorem addAssign_one (sizes : List Int) (i : CartesianIterator) :
    addAssign sizes i 1 = inc sizes i := by
  simp [addAssign, inc, applyN]

/-- [range.cartesian.iterator]/15: `i += -1` is one call of `prev`
(`operator--`, /14). -/
theorem addAssign_neg_one (sizes : List Int) (i : CartesianIterator) :
    addAssign sizes i (-1) = dec sizes i := by
  simp [addAssign, dec, applyN]

private theorem any_zip_zeros {α : Type} (l : List (List α)) (h : l.any (·.isEmpty) = true) :
    ((l.map fun _ => (0 : Int)).zip (l.map fun b => (b.length : Int))).any
      (fun p => p.1 == p.2) = true := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.map_cons, List.zip_cons_cons, List.any_cons, Bool.or_eq_true, beq_iff_eq]
    rcases h with h | h
    · left
      have : a = [] := by simpa [List.isEmpty_iff] using h
      simp [this]
    · exact Or.inr (ih h)

end CartesianIterator

namespace CartesianProductView

variable {α : Type}

/-- [range.cartesian.view]/4–5 with [range.cartesian.iterator]/23: the
iterator returned by `end()` compares equal to `default_sentinel`, whether
or not *is-empty* holds. -/
theorem endIterator_eqSentinel (v : CartesianProductView α) (c : RangeConcepts) :
    (v.endIterator c).eqSentinel v.sizes = true := by
  unfold endIterator firstBeginOrEnd CartesianIterator.eqSentinel sizes bases
  simp only [List.map_cons, List.zip_cons_cons, List.any_cons, Bool.or_eq_true, beq_iff_eq]
  by_cases he : v.isEmpty = true
  · right
    exact CartesianIterator.any_zip_zeros _ he
  · left
    simp [he, cartesianCommonArgEnd_eq]

/-- [range.cartesian.overview]/1: the elements presented from iterator `it`
on: dereference, `++`, until `it == default_sentinel`. -/
def elementsFrom (v : CartesianProductView α) : Nat → CartesianIterator → List (List α)
  | 0, _ => []
  | fuel + 1, it =>
    if it.eqSentinel v.sizes then []
    else match it.deref v.bases with
      | some t => t :: elementsFrom v fuel (it.inc v.sizes)
      | none => []

/-- [range.cartesian.overview]/1: the view of tuples calculated by the
n-ary cartesian product of the provided ranges. -/
def toList (v : CartesianProductView α) : List (List α) := v.elementsFrom v.sizeProduct v.begin

end CartesianProductView

/-- [range.cartesian.overview]/2: the sequence denoted by
`views::cartesian_product(Es...)`: a single empty tuple for the empty pack,
otherwise the elements of the `cartesian_product_view`. -/
def viewsCartesianProductElements {α : Type} (es : List (List α)) : List (List α) :=
  match viewsCartesianProduct es with
  | .singleOfEmptyTuple => [[]]
  | .cartesianProductView e rest => (CartesianProductView.ctor e rest).toList

/-! ## Checks, including the example of [range.cartesian.overview]/3 -/

section Examples

/-- [range.cartesian.overview]/3 example: `vector<int> v { 0, 1, 2 };`. -/
def exampleV : List Int := [0, 1, 2]

/-- [range.cartesian.overview]/3 example:
`views::cartesian_product(v, v, v)`. -/
def exampleVVV : CartesianProductView Int := .ctor exampleV [exampleV, exampleV]

/-- A product with bases of different sizes (2, 3, 2). -/
def example232 : CartesianProductView Int := .ctor [0, 1] [[0, 1, 2], [0, 1]]

/-- An implementation with 64-bit `size` and `difference_type`. -/
def impl64 : CartesianImpl := ⟨64, 64, by decide⟩

-- [range.cartesian.overview]/3: prints 0 0 0, 0 0 1, 0 0 2, 0 1 0, 0 1 1, ...
#guard exampleVVV.toList.take 5 == [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1]]
#guard exampleVVV.toList.length == 27
#guard exampleVVV.toList.getLast? == some [2, 2, 2]
#guard viewsCartesianProductElements [exampleV, exampleV, exampleV] == exampleVVV.toList
-- [range.cartesian.overview]/2: the empty pack gives one empty tuple.
#guard viewsCartesianProductElements ([] : List (List Int)) == [[]]
-- [range.cartesian.view]/9–11.
#guard exampleVVV.size impl64 == some 27
#guard example232.size impl64 == some 12
#guard exampleVVV.size ⟨4, 8, by decide⟩ == none
-- [range.cartesian.view]/4–5: `end()`; with an empty non-first range it is `begin()`.
#guard (exampleVVV.endIterator { common := true }).current == [3, 0, 0]
#guard ((CartesianProductView.ctor [1, 2] [([] : List Int)]).endIterator { common := true }).current
  == [0, 0]
-- [range.cartesian.iterator]/4–5: carry / borrow.
#guard (CartesianIterator.next exampleVVV.sizes ⟨[0, 2, 2]⟩).current == [1, 0, 0]
#guard (CartesianIterator.prev exampleVVV.sizes ⟨[1, 0, 0]⟩).current == [0, 2, 2]
#guard (CartesianIterator.next exampleVVV.sizes ⟨[2, 2, 2]⟩).current == [3, 0, 0]
#guard (CartesianIterator.prev exampleVVV.sizes ⟨[3, 0, 0]⟩).current == [2, 2, 2]
-- [range.cartesian.iterator]/6–8, /28, /30–31.
#guard CartesianIterator.diff exampleVVV.sizes ⟨[1, 2, 0]⟩ ⟨[0, 0, 0]⟩ == 15
#guard CartesianIterator.diff example232.sizes ⟨[1, 2, 1]⟩ ⟨[0, 1, 0]⟩ == 9
#guard CartesianIterator.minusSentinel exampleVVV.sizes ⟨[0, 0, 0]⟩ == -27
#guard CartesianIterator.sentinelMinus exampleVVV.sizes ⟨[0, 0, 1]⟩ == 26
#guard decide (CartesianIterator.distanceFromPre impl64 exampleVVV.sizes ⟨[1, 2, 0]⟩ [0, 0, 0])
#guard !decide (CartesianIterator.distanceFromPre ⟨4, 4, by decide⟩ exampleVVV.sizes ⟨[1, 2, 0]⟩
  [0, 0, 0])
-- [range.cartesian.iterator]/15–19.
#guard (CartesianIterator.addAssign exampleVVV.sizes ⟨[0, 0, 0]⟩ 15).current == [1, 2, 0]
#guard (CartesianIterator.addAssign exampleVVV.sizes ⟨[1, 2, 0]⟩ (-15)).current == [0, 0, 0]
#guard (CartesianIterator.addAssign exampleVVV.sizes ⟨[0, 0, 0]⟩ 27).current == [3, 0, 0]
#guard decide (CartesianIterator.addAssignPre exampleVVV.sizes ⟨[1, 2, 0]⟩ 12)
#guard decide (CartesianIterator.addAssignPre exampleVVV.sizes ⟨[1, 2, 0]⟩ (-15))
#guard !decide (CartesianIterator.addAssignPre exampleVVV.sizes ⟨[1, 2, 0]⟩ 13)
#guard !decide (CartesianIterator.addAssignPre exampleVVV.sizes ⟨[1, 2, 0]⟩ (-16))

/-- [range.cartesian.iterator]/15–19: on a view, for every iterator
reachable from `begin()` and every `x` satisfying the precondition /16, the
constant-time evaluation agrees with `ret` of /15, and `i + x` is at
distance `x` from `i` (/28). -/
def checkAddAssign {α : Type} (v : CartesianProductView α) : Bool :=
  let sizes := v.sizes
  let n := v.sizeProduct
  (List.range (n + 1)).all fun k =>
    let i := CartesianIterator.addAssign sizes v.begin k
    (List.range (n + 1)).all fun j =>
      let x : Int := (j : Int) - (k : Int)
      let r := CartesianIterator.addAssign sizes i x
      decide (CartesianIterator.addAssignPre sizes i x) &&
        r == CartesianIterator.addAssignConstant sizes i x &&
        CartesianIterator.diff sizes r i == x

#guard checkAddAssign exampleVVV
#guard checkAddAssign example232
#guard checkAddAssign (CartesianProductView.ctor [7, 8, 9] ([] : List (List Int)))

-- [range.cartesian.iterator]/11, /21, /22–24, /32, /34.
#guard (CartesianIterator.mk [1, 2, 0]).deref example232.bases == some [1, 2, 0]
#guard (CartesianIterator.mk [2, 0, 0]).deref example232.bases == none
#guard CartesianIterator.subscript example232.bases ⟨[0, 0, 0]⟩ 11 == some [1, 2, 1]
#guard CartesianIterator.cmp ⟨[0, 2, 1]⟩ ⟨[1, 0, 0]⟩ == .lt
#guard CartesianIterator.cmp ⟨[1, 0, 1]⟩ ⟨[1, 0, 0]⟩ == .gt
#guard (CartesianIterator.mk [1, 0, 2]).eqSentinel exampleVVV.sizes == false
#guard (CartesianIterator.mk [3, 0, 0]).eqSentinel exampleVVV.sizes == true
#guard CartesianIterator.iterSwap example232.bases ⟨[0, 0, 0]⟩ ⟨[1, 2, 1]⟩
  == some [[1, 0], [2, 1, 0], [1, 0]]
-- [range.cartesian.iterator]/1.
#guard CartesianIterator.iteratorConcept { randomAccess := true }
  [{ randomAccess := true, sized := true }] == .randomAccess
#guard CartesianIterator.iteratorConcept { randomAccess := true, bidirectional := true }
  [{ randomAccess := true, bidirectional := true, common := true }] == .bidirectional
#guard CartesianIterator.iteratorConcept { forward := true } [{ forward := true }] == .forward
#guard CartesianIterator.iteratorConcept {} [{ forward := true }] == .input

end Examples

end CppStd.Ranges.Part08
