import CppStd.Ranges.Part03.Filter

/-!
# [range.take] and [range.take.while]

`views::take`, `take_view`, `take_view::sentinel`, `views::take_while`,
`take_while_view` and `take_while_view::sentinel`.
-/

namespace CppStd.Ranges.Part03

/-! ## [range.take.overview] -/

/-- [range.take.overview]/2, [range.drop.overview]/2: the classification of
`T = remove_cvref_t<decltype((E))>` that `views::take` and `views::drop`
dispatch on. -/
inductive AdaptedKind where
  /-- A specialization of `empty_view` ([range.empty.view]). -/
  | emptyView
  /-- A specialization of `optional` that models `view`. -/
  | optionalView
  /-- A specialization of `span` ([views.span]). -/
  | span
  /-- A specialization of `basic_string_view` ([string.view]). -/
  | basicStringView
  /-- A specialization of `subrange` ([range.subrange]); `storeSize` is
  `T::StoreSize`. -/
  | subrange (storeSize : Bool)
  /-- A specialization of `iota_view` ([range.iota.view]). -/
  | iotaView
  /-- A specialization of `repeat_view` ([range.repeat.view]). -/
  | repeatView
  /-- Anything else. -/
  | other
  deriving DecidableEq, Repr

/-- [range.take.overview]/2, [range.drop.overview]/2: the facts about `T`
used by the dispatch. -/
structure AdaptedArg where
  /-- Which kind of type `T` is. -/
  kind : AdaptedKind
  /-- `T` models `random_access_range`. -/
  randomAccess : Bool
  /-- `T` models `sized_range`. -/
  sized : Bool
  deriving DecidableEq, Repr

/-- [range.take.overview]/2: the expressions `views::take(E, F)` can be
expression-equivalent to. -/
inductive TakeForm where
  /-- `((void)F, decay-copy(E))`, with the evaluations of `E` and `F`
  indeterminately sequenced. -/
  | decayCopy
  /-- `(static_cast<D>(F) == D() ? ((void)E, T()) : decay-copy(E))`. -/
  | optionalCond
  /-- `span<typename T::element_type>(ranges::begin(E), ranges::begin(E) +
  std::min<D>(ranges::distance(E), F))`, `E` evaluated only once. -/
  | spanPrefix
  /-- `T(ranges::begin(E), ranges::begin(E) + min…)` for a
  `basic_string_view` `T`. -/
  | stringViewPrefix
  /-- `subrange<iterator_t<T>>(ranges::begin(E), ranges::begin(E) + min…)`. -/
  | subrangePrefix
  /-- `iota_view(*ranges::begin(E), *(ranges::begin(E) + min…))`. -/
  | iotaPrefix
  /-- `views::repeat(*E.value_, std::min<D>(ranges::distance(E), F))`. -/
  | repeatSized
  /-- `views::repeat(*E.value_, static_cast<D>(F))`. -/
  | repeatUnsized
  /-- `take_view(E, F)`. -/
  | takeView
  deriving DecidableEq, Repr

/-- [range.take.overview]/2: `views::take(E, F)`. If `decltype((F))` does
not model `convertible_to<D>` the expression is ill-formed; otherwise the
first applicable case is chosen. -/
def viewsTake (fConvertibleToD : Bool) (a : AdaptedArg) : Except Conformance TakeForm :=
  if !fConvertibleToD then .error .illFormed
  else .ok <|
    match a.kind with
    | .emptyView => .decayCopy
    | .optionalView => .optionalCond
    | .span => if a.randomAccess && a.sized then .spanPrefix else .takeView
    | .basicStringView => if a.randomAccess && a.sized then .stringViewPrefix else .takeView
    | .subrange _ => if a.randomAccess && a.sized then .subrangePrefix else .takeView
    | .iotaView => if a.randomAccess && a.sized then .iotaPrefix else .takeView
    | .repeatView => if a.sized then .repeatSized else .repeatUnsized
    | .other => .takeView

/-- [range.take.overview]/2: `views::take(E, F)` is ill-formed exactly when
`F` is not convertible to the difference type. -/
theorem viewsTake_illFormed_iff (c : Bool) (a : AdaptedArg) :
    viewsTake c a = .error .illFormed ↔ c = false := by
  unfold viewsTake; cases c <;> simp

/-- [range.take.overview]/2: the elements each form denotes, for an argument
range with elements `l` (for `repeatUnsized` the argument is unbounded and
only `value` = `*E.value_` matters) and `F` = `n ≥ 0`: the prefix forms
denote `[begin, begin + min(distance(E), F))`. -/
def TakeForm.denote {E : Type} (f : TakeForm) (value : E) (l : List E) (n : Nat) : List E :=
  match f with
  | .decayCopy => l
  | .optionalCond => if n = 0 then [] else l
  | .spanPrefix | .stringViewPrefix | .subrangePrefix | .iotaPrefix =>
      l.take (min l.length n)
  | .repeatSized => List.replicate (min l.length n) value
  | .repeatUnsized => List.replicate n value
  | .takeView => l.take n

/-- [range.take.overview]/1–2: every special case of `views::take` for a
bounded argument denotes the same elements as `take_view` would: the first
`N` elements, or all if there are fewer. The hypotheses record the shape of
the argument: an `empty_view` has no elements, an `optional` at most one,
and a sized `repeat_view` consists of copies of `*E.value_`. -/
theorem TakeForm.denote_eq_take {E : Type} (f : TakeForm) (value : E) (l : List E) (n : Nat)
    (hne : f ≠ .repeatUnsized)
    (hempty : f = .decayCopy → l = [])
    (hopt : f = .optionalCond → l.length ≤ 1)
    (hrep : f = .repeatSized → l = List.replicate l.length value) :
    f.denote value l n = l.take n := by
  have hmin : l.take (min l.length n) = l.take n := by
    rcases Nat.le_total l.length n with h | h
    · rw [Nat.min_eq_left h, List.take_of_length_le (Nat.le_refl _), List.take_of_length_le h]
    · rw [Nat.min_eq_right h]
  cases f with
  | decayCopy => simp [TakeForm.denote, hempty rfl]
  | optionalCond =>
    have := hopt rfl
    by_cases h0 : n = 0
    · simp [TakeForm.denote, h0]
    · simp only [TakeForm.denote, h0, if_false]
      exact (List.take_of_length_le (by omega)).symm
  | spanPrefix => exact hmin
  | stringViewPrefix => exact hmin
  | subrangePrefix => exact hmin
  | iotaPrefix => exact hmin
  | repeatSized =>
    have h := hrep rfl
    simp only [TakeForm.denote]
    rw [← hmin]
    conv => rhs; rw [h, List.take_replicate]
    simp [Nat.min_comm]
  | repeatUnsized => exact absurd rfl hne
  | takeView => rfl

/-- [range.take.overview]/3 (example): `is | views::take(5)` for
`is = {0,…,9}` prints `0 1 2 3 4`; a `vector` argument selects
`take_view`. -/
example : (viewsTake true ⟨.other, true, true⟩).toOption = some .takeView ∧
    TakeForm.takeView.denote 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] 5 = [0, 1, 2, 3, 4] := by decide

/-! ## [range.take.view] -/

/-- [iterators.counted]: `counted_iterator<I>`: the underlying iterator
`base()` and the distance to the end `count()`. -/
structure CountedIterator (I : Type) where
  /-- `base()`. -/
  current : I
  /-- `count()`. -/
  length : Int
  deriving DecidableEq, Repr

/-- [range.take.view] (synopsis): the exposition-only members
`V base_ = V()` and `range_difference_t<V> count_ = 0`. -/
structure TakeView (I S E : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `count_`. -/
  count_ : Int := 0

/-- [range.take.sentinel] (synopsis): *sentinel*`<Const>`: the
exposition-only member `end_`. -/
structure TakeView.Sentinel (S : Type) where
  /-- The exposition-only member `end_`. -/
  end_ : S
  deriving DecidableEq, Repr

/-- [range.take.view] (synopsis): the possible results of `begin()`: an
iterator of the underlying view or a `counted_iterator`. -/
inductive TakeView.Begin (I : Type) where
  /-- `ranges::begin(base_)`. -/
  | iter (i : I)
  /-- `counted_iterator(…)`. -/
  | counted (c : CountedIterator I)
  deriving DecidableEq, Repr

/-- [range.take.view] (synopsis): the possible results of `end()`. -/
inductive TakeView.End (I S : Type) where
  /-- `ranges::begin(base_) + range_difference_t<V>(size())`. -/
  | iter (i : I)
  /-- `default_sentinel` ([default.sentinel]). -/
  | defaultSentinel
  /-- *sentinel*`<Const>{ranges::end(base_)}`. -/
  | sentinel (s : TakeView.Sentinel S)
  deriving DecidableEq, Repr

namespace TakeView

variable {I S E : Type}

/-- [range.take.view] (synopsis): the template requires `view<V>`; the
defaulted default constructor requires `default_initializable<V>`. -/
def defaultCtorUsable (vt : ViewType) : Bool := vt.defaultInit

/-- [range.take.view]/1–2: `take_view(V base, range_difference_t<V> count)`.
*Preconditions*: `count >= 0` is `true` (otherwise undefined behavior).
*Effects*: initializes `base_` with `std::move(base)` and `count_` with
`count`. -/
def ctor (base : Rng I S E) (count : Int) : Outcome (TakeView I S E) :=
  if 0 ≤ count then .ok ⟨base, count⟩ else .ub

/-- [range.take.view]/1: construction is defined exactly when
`count >= 0`. -/
theorem ctor_defined_iff (b : Rng I S E) (count : Int) :
    (ctor b count).isDefined = decide (0 ≤ count) := by
  unfold ctor; split <;> simp_all [Outcome.isDefined, Outcome.ub]

/-- [range.take.view] (synopsis): `base() const &` (requires
`copy_constructible<V>`) returns `base_`; `base() &&` returns
`std::move(base_)`. -/
def base (v : TakeView I S E) : Rng I S E := v.base_

/-- [range.take.view] (synopsis): usability of the `base()` overloads. -/
def baseUsable (vt : ViewType) (objCat : ValueCategory) : Bool :=
  if objCat = .lvalue then vt.copyConstructible else true

/-- [range.take.view] (synopsis): the non-const `begin()`/`end()` require
`!simple-view<V>`; the const ones require `range<const V>`. -/
def hasBeginEnd (c : Bool) (vt : ViewType) : Bool :=
  if c then vt.const.isSome else !vt.simple

/-- [range.take.view] (synopsis): `size()` requires `sized_range<V>` (const:
`sized_range<const V>`). -/
def sizeRequires (c : Bool) (vt : ViewType) : Bool :=
  match vt.maybeConst c with
  | some b => b.sized
  | none => false

/-- [range.take.view] (synopsis): `size()`: `auto n = ranges::size(base_);
return ranges::min(n, static_cast<decltype(n)>(count_));`. `rsize` is
`ranges::size(base_)`; `count_ ≥ 0` by [range.take.view]/1, and its
conversion to the size type is assumed value-preserving. -/
def size (rsize : Nat) (v : TakeView I S E) : Nat := min rsize v.count_.toNat

/-- [range.take.view] (synopsis): `reserve_hint()` (always available): if
*Base* models `approximately_sized_range`, with
`n = ranges::reserve_hint(base_)` converted to the difference type, returns
*to-unsigned-like*`(ranges::min(n, count_))`; otherwise
*to-unsigned-like*`(count_)`. `hint` is `ranges::reserve_hint(base_)`. -/
def reserveHint (b : RangeType) (hint : Nat) (v : TakeView I S E) : Nat :=
  if b.approxSized then (min (hint : Int) v.count_).toNat else v.count_.toNat

/-- [range.take.view] (synopsis): `begin()` (both overloads, for *Base* =
`V` or `const V` with facts `b`): if *Base* is a `sized_range`, then
`ranges::begin(base_)` if it is a `random_access_range`, else
`counted_iterator(ranges::begin(base_), range_difference_t(size()))`;
otherwise, if `sized_sentinel_for<sentinel_t, iterator_t>`,
`counted_iterator(it, std::min(count_, ranges::end(base_) - it))` for
`it = ranges::begin(base_)`; otherwise
`counted_iterator(ranges::begin(base_), count_)`. -/
def begin (b : RangeType) (rsize : Nat) (v : TakeView I S E) : Begin I :=
  if b.sized then
    if b.models .randomAccess then .iter v.base_.begin
    else .counted ⟨v.base_.begin, size rsize v⟩
  else if b.sizedSentinel then
    .counted ⟨v.base_.begin, min v.count_ (v.base_.sentDiff v.base_.end_ v.base_.begin)⟩
  else .counted ⟨v.base_.begin, v.count_⟩

/-- [range.take.view] (synopsis): `end()` (both overloads): if *Base* is a
`sized_range`, then `ranges::begin(base_) + range_difference_t(size())` if
it is a `random_access_range`, else `default_sentinel`; otherwise, if
`sized_sentinel_for<sentinel_t, iterator_t>`, `default_sentinel`; otherwise
*sentinel*`<Const>{ranges::end(base_)}`. -/
def end_ (b : RangeType) (rsize : Nat) (v : TakeView I S E) : End I S :=
  if b.sized then
    if b.models .randomAccess then .iter (v.base_.advance v.base_.begin (size rsize v))
    else .defaultSentinel
  else if b.sizedSentinel then .defaultSentinel
  else .sentinel ⟨v.base_.end_⟩

/-- [range.take.view] (synopsis): `begin()` returns a plain iterator exactly
when `end()` does (the sized random-access case, where the view is a common
range), and a `counted_iterator` otherwise. -/
theorem begin_iter_iff_end_iter (b : RangeType) (rsize : Nat) (v : TakeView I S E) :
    (∃ i, begin b rsize v = .iter i) ↔ (∃ i, end_ b rsize v = .iter i) := by
  unfold begin end_
  cases b.sized <;> cases b.models .randomAccess <;> cases b.sizedSentinel <;> simp

/-- [range.take.view] (synopsis): `size()` never exceeds `count_` nor the
size of the base. -/
theorem size_le (rsize : Nat) (v : TakeView I S E) :
    size rsize v ≤ rsize ∧ size rsize v ≤ v.count_.toNat :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-! ## [range.take.sentinel] -/

/-- [range.take.sentinel]/1 *Effects*: *sentinel*`(sentinel_t<Base> end)`
initializes `end_` with `end`. -/
def Sentinel.ctor (e : S) : Sentinel S := ⟨e⟩

/-- [range.take.sentinel]/2: the converting constructor requires
`Const && convertible_to<sentinel_t<V>, sentinel_t<Base>>`. -/
def Sentinel.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.sentConvertibleToConst

/-- [range.take.sentinel]/2 *Effects*: *sentinel*`(sentinel<!Const> s)`
initializes `end_` with `std::move(s.end_)`. -/
def Sentinel.convert {S' : Type} (conv : S → S') (s : Sentinel S) : Sentinel S' := ⟨conv s.end_⟩

/-- [range.take.sentinel]/3 *Effects*: `base()` is equivalent to
`return end_;`. -/
def Sentinel.base (s : Sentinel S) : S := s.end_

/-- [range.take.sentinel]/4 *Effects*: `operator==(y, x)` for a
`counted_iterator` `y` (*CI*`<Const>` or, given
`sentinel_for<sentinel_t<Base>, iterator_t<maybe-const<OtherConst, V>>>`,
*CI*`<OtherConst>`) and a sentinel `x` is equivalent to
`return y.count() == 0 || y.base() == x.end_;`. -/
def Sentinel.eq (ops : IterOps I S E) (y : CountedIterator I) (x : Sentinel S) : Bool :=
  y.length == 0 || ops.eqSent y.current x.end_

/-! ## The sequence a `take_view` denotes -/

/-- The range a `take_view` presents in the `counted_iterator` cases, as
given by its members: iterators are `counted_iterator`s (underlying iterator
and remaining count), incremented as in [counted.iter.nav], and comparison
with the end is [range.take.sentinel]/4. -/
def rng (b : Rng I S E) (n : Nat) : Rng (I × Nat) S E :=
  { deref := fun c => b.deref c.1
    next := fun c => (b.next c.1, c.2 - 1)
    prev := fun c => (b.prev c.1, c.2 + 1)
    advance := fun c k => (b.advance c.1 k, (c.2 - k).toNat)
    diff := fun x y => (y.2 : Int) - x.2
    sentDiff := fun _ c => c.2
    eq := fun x y => x.2 == y.2
    lt := fun x y => decide (y.2 < x.2)
    cmp := fun x y => compare y.2 x.2
    eqSent := fun c s => c.2 == 0 || b.eqSent c.1 s
    begin := (b.begin, n)
    end_ := b.end_ }

/-- [range.take.overview]: The taken range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (n : Nat) : (rng b n).Finite where
  dist c := fin.dist c.1
  step c h := by
    have h' : (c.2 == 0 || b.eqSent c.1 b.end_) = false := h
    simp at h'
    exact fin.step c.1 h'.2

/-- `rng`'s end test is the sentinel comparison of [range.take.sentinel]/4. -/
theorem rng_eqSent (b : Rng I S E) (N : Nat) (c : I × Nat) :
    (rng b N).eqSent c (rng b N).end_ =
      Sentinel.eq b.toIterOps ⟨c.1, c.2⟩ (Sentinel.ctor b.end_) := by
  show (c.2 == 0 || b.eqSent c.1 b.end_) = (((c.2 : Nat) : Int) == 0 || b.eqSent c.1 b.end_)
  cases c.2 <;> simp
  omega

/-- [range.take.overview]: Traversal of the taken range from a counted iterator with `n` left
yields the first `n` elements of the underlying traversal. -/
theorem listFrom_rng (b : Rng I S E) (fin : b.Finite) (N n : Nat) (i : I) :
    (rng b N).listFrom (rngFinite b fin N) (i, n) = (b.listFrom fin i).take n := by
  induction n generalizing i with
  | zero =>
    have h' : (rng b N).eqSent (i, 0) (rng b N).end_ = true := rfl
    rw [Rng.listFrom_end _ _ _ h']; simp
  | succ n ih =>
    by_cases h : b.eqSent i b.end_ = true
    · have h' : (rng b N).eqSent (i, n + 1) (rng b N).end_ = true := by
        show ((n + 1 == 0) || b.eqSent i b.end_) = true
        simp [h]
      rw [Rng.listFrom_end _ _ _ h', Rng.listFrom_end _ _ _ h]; rfl
    · have h' : ¬ (rng b N).eqSent (i, n + 1) (rng b N).end_ = true := by
        show ¬ ((n + 1 == 0) || b.eqSent i b.end_) = true
        simp [h]
      rw [Rng.listFrom_cons _ _ _ h', Rng.listFrom_cons _ _ _ h, List.take_succ_cons]
      show b.deref i :: (rng b N).listFrom (rngFinite b fin N) (b.next i, n) = _
      rw [ih]

/-- [range.take.overview]/1: `take_view` produces a view of the first `N`
elements from another view, or all the elements if the adapted view contains
fewer than `N`. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (n : Nat) :
    (rng b n).toList (rngFinite b fin n) = (b.toList fin).take n :=
  listFrom_rng b fin n n b.begin

/-- [range.take.view] (synopsis): `size()` is the number of elements of the
view when `ranges::size(base_)` is the number of elements of the base. -/
theorem size_eq_length (v : TakeView I S E) (fin : v.base_.Finite) :
    size (v.base_.toList fin).length v =
      ((rng v.base_ v.count_.toNat).toList (rngFinite _ fin _)).length := by
  rw [toList_rng, List.length_take, size, Nat.min_comm]

/-- [range.take.overview]/3 (example): taking 5 of `{0,…,9}` prints
`0 1 2 3 4`. -/
def exampleTake : List Nat :=
  (rng (Rng.ofList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) 5).toList (rngFinite _ (Rng.ofListFinite _) _)

#guard exampleTake = [0, 1, 2, 3, 4]

/-- [range.take.view] (synopsis): for a sized random-access base (a
`vector` of 10) and count 5, `begin()` is `ranges::begin(base_)` and `end()`
is `ranges::begin(base_) + 5`; with count 20, `end()` is `begin + 10`. -/
example :
    let b : RangeType := { concept := .contiguous, category := .randomAccess, sized := true }
    let r := Rng.ofList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    begin b 10 ⟨r, 5⟩ = .iter 0 ∧ end_ b 10 ⟨r, 5⟩ = .iter 5 ∧ end_ b 10 ⟨r, 20⟩ = .iter 10 := by
  decide

end TakeView

/-! ## [range.take.while.view] -/

/-- [range.take.while.view] (synopsis): the template is constrained by
`view<V>`, `input_range<V>`, `is_object_v<Pred>` and
`indirect_unary_predicate<const Pred, iterator_t<V>>`. -/
def TakeWhileView.templateConstraint (isView inputRange indirectUnaryPredicate : Bool)
    (pred : CppType) : Bool :=
  isView && inputRange && pred.isObjectType && indirectUnaryPredicate

/-- [range.take.while.view] (synopsis): the exposition-only members
`V base_ = V()` and *movable-box*`<Pred> pred_`. -/
structure TakeWhileView (I S E : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `pred_`. -/
  pred_ : MovableBox (E → Bool)

/-- [range.take.while.sentinel] (synopsis): *sentinel*`<Const>`: the
exposition-only members `end_` and `const Pred* pred_ = nullptr` (`none` is
the null pointer; a non-null pointer is identified with the predicate it
points to). -/
structure TakeWhileView.Sentinel (S E : Type) where
  /-- The exposition-only member `end_`. -/
  end_ : S
  /-- The exposition-only member `pred_`. -/
  pred_ : Option (E → Bool) := none

namespace TakeWhileView

variable {I S E : Type}

/-- [range.take.while.view] (synopsis): the defaulted default constructor
requires `default_initializable<V> && default_initializable<Pred>`. -/
def defaultCtorUsable (vt : ViewType) (predDefaultInit : Bool) : Bool :=
  vt.defaultInit && predDefaultInit

/-- [range.take.while.view]/1 *Effects*: `take_while_view(V base, Pred
pred)` initializes `base_` with `std::move(base)` and `pred_` with
`std::move(pred)`. -/
def ctor (base : Rng I S E) (pred : E → Bool) : TakeWhileView I S E := ⟨base, some pred⟩

/-- [range.take.while.view] (synopsis): `base()` returns `base_` (copy for
`const &`, requiring `copy_constructible<V>`; move for `&&`). -/
def base (v : TakeWhileView I S E) : Rng I S E := v.base_

/-- [range.take.while.view]/2 *Effects*: `pred()` is equivalent to
`return *pred_;` (undefined if the box has no value, [range.move.wrap]). -/
def pred (v : TakeWhileView I S E) : Outcome (E → Bool) :=
  match v.pred_ with
  | some p => .ok p
  | none => .ub

/-- [range.take.while.view] (synopsis): the non-const `begin()`/`end()`
require `!simple-view<V>`; the const ones require `range<const V> &&
indirect_unary_predicate<const Pred, iterator_t<const V>>`. -/
def hasBeginEnd (c : Bool) (vt : ViewType) (constPredOk : Bool) : Bool :=
  if c then vt.const.isSome && constPredOk else !vt.simple

/-- [range.take.while.view] (synopsis): `begin()` returns
`ranges::begin(base_)`. -/
def begin (v : TakeWhileView I S E) : I := v.base_.begin

/-- [range.take.while.view] (synopsis): `end()` returns
*sentinel*`<Const>(ranges::end(base_), addressof(*pred_))`; `*pred_` is
undefined if the box has no value. -/
def end_ (v : TakeWhileView I S E) : Outcome (Sentinel S E) :=
  match v.pred_ with
  | some p => .ok ⟨v.base_.end_, some p⟩
  | none => .ub

/-! ## [range.take.while.sentinel] -/

/-- [range.take.while.sentinel] (synopsis): the default member initializers
`end_ = sentinel_t<Base>()`, `pred_ = nullptr`. -/
def Sentinel.default (valueInit : S) : Sentinel S E := { end_ := valueInit }

/-- [range.take.while.sentinel]/1 *Effects*: *sentinel*`(sentinel_t<Base>
end, const Pred* pred)` initializes `end_` with `end` and `pred_` with
`pred`. -/
def Sentinel.ctor (e : S) (pred : Option (E → Bool)) : Sentinel S E := ⟨e, pred⟩

/-- [range.take.while.sentinel]/2: the converting constructor requires
`Const && convertible_to<sentinel_t<V>, sentinel_t<Base>>`. -/
def Sentinel.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.sentConvertibleToConst

/-- [range.take.while.sentinel]/2 *Effects*: *sentinel*`(sentinel<!Const>
s)` initializes `end_` with `std::move(s.end_)` and `pred_` with
`s.pred_`. -/
def Sentinel.convert {S' : Type} (conv : S → S') (s : Sentinel S E) : Sentinel S' E :=
  ⟨conv s.end_, s.pred_⟩

/-- [range.take.while.sentinel] (synopsis): `base()` returns `end_`. -/
def Sentinel.base (s : Sentinel S E) : S := s.end_

/-- [range.take.while.sentinel]/3 *Effects*: `operator==(x, y)` for an
underlying iterator `x` and a sentinel `y` is equivalent to
`return y.end_ == x || !invoke(*y.pred_, *x);`. The right operand of `||`
is evaluated only if the left is `false`; dereferencing a null `pred_` is
undefined. -/
def Sentinel.eq (ops : IterOps I S E) (x : I) (y : Sentinel S E) : Outcome Bool :=
  if ops.eqSent x y.end_ then .ok true
  else match y.pred_ with
    | some p => .ok (!p (ops.deref x))
    | none => .ub

/-- [range.take.while.view] (synopsis), [range.take.while.sentinel]/3:
comparing with the sentinel returned by `end()` is always defined. -/
theorem eq_end_defined (v : TakeWhileView I S E) (s : Sentinel S E) (x : I)
    (h : end_ v = .ok s) : (Sentinel.eq v.base_.toIterOps x s).isDefined = true := by
  unfold end_ at h
  cases hp : v.pred_ with
  | none => simp [hp, Outcome.ub] at h
  | some p =>
    simp [hp] at h; subst h
    unfold Sentinel.eq; split <;> rfl

/-! ## The sequence a `take_while_view` denotes -/

/-- The range a `take_while_view` with predicate `p` presents, as given by
its members: `begin()` is `ranges::begin(base_)`, iterators are those of the
base, and comparison with the end is [range.take.while.sentinel]/3. -/
def rng (b : Rng I S E) (p : E → Bool) : Rng I S E :=
  { b with eqSent := fun i s => b.eqSent i s || !p (b.deref i) }

/-- [range.take.while.overview]: The range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (p : E → Bool) : (rng b p).Finite where
  dist := fin.dist
  step i h := by
    have h' : (b.eqSent i b.end_ || !p (b.deref i)) = false := h
    simp at h'
    exact fin.step i h'.1

/-- `rng`'s end test is the sentinel comparison of
[range.take.while.sentinel]/3 with the sentinel returned by `end()`. -/
theorem rng_eqSent (b : Rng I S E) (p : E → Bool) (i : I) :
    Sentinel.eq b.toIterOps i ⟨b.end_, some p⟩ = .ok ((rng b p).eqSent i (rng b p).end_) := by
  show _ = Except.ok (b.eqSent i b.end_ || !p (b.deref i))
  unfold Sentinel.eq
  cases b.eqSent i b.end_ <;> simp

/-- [range.take.while.overview]: Traversal of the take-while range from `i` is the longest prefix of the
underlying traversal whose elements satisfy the predicate. -/
theorem listFrom_rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) (i : I) :
    (rng b p).listFrom (rngFinite b fin p) i = (b.listFrom fin i).takeWhile p := by
  induction hn : fin.dist i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst hn
    by_cases h : b.eqSent i b.end_ = true
    · have h' : (rng b p).eqSent i (rng b p).end_ = true := by
        show (b.eqSent i b.end_ || !p (b.deref i)) = true
        simp [h]
      rw [Rng.listFrom_end _ _ _ h', Rng.listFrom_end _ _ _ h]; rfl
    · rw [Rng.listFrom_cons _ _ _ h]
      by_cases hp : p (b.deref i) = true
      · have h' : ¬ (rng b p).eqSent i (rng b p).end_ = true := by
          show ¬ (b.eqSent i b.end_ || !p (b.deref i)) = true
          simp [h, hp]
        rw [Rng.listFrom_cons _ _ _ h', List.takeWhile_cons_of_pos hp]
        show b.deref i :: (rng b p).listFrom (rngFinite b fin p) (b.next i) = _
        rw [ih _ (fin.step i (by simpa using h)) _ rfl]
      · have h' : (rng b p).eqSent i (rng b p).end_ = true := by
          show (b.eqSent i b.end_ || !p (b.deref i)) = true
          simp [hp]
        rw [Rng.listFrom_end _ _ _ h', List.takeWhile_cons_of_neg hp]

/-- [range.take.while.overview]: The elements of a `take_while_view`. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    (rng b p).toList (rngFinite b fin p) = (b.toList fin).takeWhile p :=
  listFrom_rng b fin p b.begin

/-- [range.take.while.overview]/1: `take_while_view` produces a view of the
range `[ranges::begin(r), ranges::find_if_not(r, pred))`: its elements
followed by the elements of `[ranges::find_if_not(r, pred), ranges::end(r))`
are the elements of `r`. -/
theorem toList_rng_append (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    (rng b p).toList (rngFinite b fin p) ++ b.listFrom fin (b.findIfNot fin p b.begin) =
      b.toList fin := by
  rw [toList_rng, Rng.listFrom_findIfNot]
  exact List.takeWhile_append_dropWhile

/-- [range.take.while.overview]/3 (example): `take_while(small)` with
`small(x) = x < 5` over the integers `0 … 9` prints `0 1 2 3 4`. -/
def exampleSmallInts : List Nat :=
  (rng (Rng.ofList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (fun x => x < 5)).toList
    (rngFinite _ (Rng.ofListFinite _) _)

#guard exampleSmallInts = [0, 1, 2, 3, 4]

/-- [range.take.while.overview]/3 (example, continued): the view is over an
input stream, so the element `5` that made the sentinel comparison `true`
was already extracted; the next extraction yields `6`. -/
def exampleNextExtracted : Option Nat :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].drop (exampleSmallInts.length + 1)).head?

#guard exampleNextExtracted = some 6

end TakeWhileView

end CppStd.Ranges.Part03
