import CppStd.Ranges.Part03.Take

/-!
# [range.drop] and [range.drop.while]

`views::drop`, `drop_view`, `views::drop_while` and `drop_while_view`.
-/

namespace CppStd.Ranges.Part03

/-- [range.range]: traversal from a position does not depend on which
iterator the range object designates as its beginning. -/
theorem Rng.listFrom_withBegin {I S E : Type} (b : Rng I S E) (fin : b.Finite) (j i : I) :
    ({ b with begin := j } : Rng I S E).listFrom ⟨fin.dist, fin.step⟩ i = b.listFrom fin i := by
  induction hn : fin.dist i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst hn
    by_cases h : b.eqSent i b.end_ = true
    · have h' : ({ b with begin := j } : Rng I S E).eqSent i
          ({ b with begin := j } : Rng I S E).end_ = true := h
      rw [Rng.listFrom_end _ _ _ h', Rng.listFrom_end _ _ _ h]
    · have h' : ¬ ({ b with begin := j } : Rng I S E).eqSent i
          ({ b with begin := j } : Rng I S E).end_ = true := h
      rw [Rng.listFrom_cons _ _ _ h', Rng.listFrom_cons _ _ _ h]
      show b.deref i :: ({ b with begin := j } : Rng I S E).listFrom ⟨fin.dist, fin.step⟩
        (b.next i) = _
      rw [ih _ (fin.step i (by simpa using h)) _ rfl]

/-! ## [range.drop.overview] -/

/-- [range.drop.overview]/2: the expressions `views::drop(E, F)` can be
expression-equivalent to. -/
inductive DropForm where
  /-- `((void)F, decay-copy(E))`, evaluations of `E` and `F` indeterminately
  sequenced (for `empty_view`, and for an unsized `repeat_view`). -/
  | decayCopy
  /-- `(static_cast<D>(F) == D() ? decay-copy(E) : ((void)E, T()))`. -/
  | optionalCond
  /-- `span<typename T::element_type>(ranges::begin(E) +
  std::min<D>(ranges::distance(E), F), ranges::end(E))`. -/
  | spanSuffix
  /-- `T(ranges::begin(E) + min…, ranges::end(E))` for a `basic_string_view`,
  `iota_view`, or `subrange` with `StoreSize == false`. -/
  | sameTypeSuffix
  /-- `T(ranges::begin(E) + min…, ranges::end(E),
  to-unsigned-like(ranges::distance(E) - min…))` for a (size-storing)
  `subrange`; `E` and `F` each evaluated only once. -/
  | subrangeSizedSuffix
  /-- `views::repeat(*E.value_, ranges::distance(E) -
  std::min<D>(ranges::distance(E), F))`. -/
  | repeatSized
  /-- `drop_view(E, F)`. -/
  | dropView
  deriving DecidableEq, Repr

/-- [range.drop.overview]/2: `views::drop(E, F)`. If `decltype((F))` does
not model `convertible_to<D>` the expression is ill-formed; otherwise the
first applicable case is chosen. -/
def viewsDrop (fConvertibleToD : Bool) (a : AdaptedArg) : Except Conformance DropForm :=
  if !fConvertibleToD then .error .illFormed
  else .ok <|
    match a.kind with
    | .emptyView => .decayCopy
    | .optionalView => .optionalCond
    | .span => if a.randomAccess && a.sized then .spanSuffix else .dropView
    | .basicStringView => if a.randomAccess && a.sized then .sameTypeSuffix else .dropView
    | .iotaView => if a.randomAccess && a.sized then .sameTypeSuffix else .dropView
    | .subrange storeSize =>
        if a.randomAccess && a.sized then
          (if storeSize then .subrangeSizedSuffix else .sameTypeSuffix)
        else .dropView
    | .repeatView => if a.sized then .repeatSized else .decayCopy
    | .other => .dropView

/-- [range.drop.overview]/2: `views::drop(E, F)` is ill-formed exactly when
`F` is not convertible to the difference type. -/
theorem viewsDrop_illFormed_iff (c : Bool) (a : AdaptedArg) :
    viewsDrop c a = .error .illFormed ↔ c = false := by
  unfold viewsDrop; cases c <;> simp

/-- [range.drop.overview]/2: the elements each form denotes for a bounded
argument with elements `l`, `value` = `*E.value_` and `F` = `n ≥ 0`: the
suffix forms denote `[begin + min(distance(E), F), end)`. -/
def DropForm.denote {E : Type} (f : DropForm) (value : E) (l : List E) (n : Nat) : List E :=
  match f with
  | .decayCopy => l
  | .optionalCond => if n = 0 then l else []
  | .spanSuffix | .sameTypeSuffix | .subrangeSizedSuffix => l.drop (min l.length n)
  | .repeatSized => List.replicate (l.length - min l.length n) value
  | .dropView => l.drop n

/-- [range.drop.overview]/2: the size passed to the size-storing `subrange`
constructor, *to-unsigned-like*`(ranges::distance(E) -
std::min<D>(ranges::distance(E), F))`. -/
def dropSubrangeSize (distance f : Int) : Nat := (distance - min distance f).toNat

/-- [range.drop.overview]/1–2: every special case of `views::drop` for a
bounded argument denotes the same elements as `drop_view` would: all but
the first `N`, or none if there are fewer than `N`. The hypotheses record
the shape of the argument: `decay-copy(E)` is chosen for an `empty_view`
(no elements); an `optional` has at most one element; a sized `repeat_view`
consists of copies of `*E.value_`. -/
theorem DropForm.denote_eq_drop {E : Type} (f : DropForm) (value : E) (l : List E) (n : Nat)
    (hempty : f = .decayCopy → l = [])
    (hopt : f = .optionalCond → l.length ≤ 1)
    (hrep : f = .repeatSized → l = List.replicate l.length value) :
    f.denote value l n = l.drop n := by
  have hmin : l.drop (min l.length n) = l.drop n := by
    rcases Nat.le_total l.length n with h | h
    · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
    · rw [Nat.min_eq_right h]
  cases f with
  | decayCopy => simp [DropForm.denote, hempty rfl]
  | optionalCond =>
    have := hopt rfl
    by_cases h0 : n = 0
    · simp [DropForm.denote, h0]
    · simp only [DropForm.denote, h0, if_false]
      exact (List.drop_of_length_le (by omega)).symm
  | spanSuffix => exact hmin
  | sameTypeSuffix => exact hmin
  | subrangeSizedSuffix => exact hmin
  | repeatSized =>
    have h := hrep rfl
    simp only [DropForm.denote]
    conv => rhs; rw [h, List.drop_replicate]
    congr 1
    omega
  | dropView => rfl

/-- [range.drop.overview]/2: the size given to a size-storing `subrange` is
the number of remaining elements. -/
theorem dropSubrangeSize_eq {E : Type} (l : List E) (n : Nat) :
    dropSubrangeSize l.length n = (l.drop n).length := by
  simp only [dropSubrangeSize, List.length_drop]
  omega

/-- [range.drop.overview]/2: the unsized `repeat_view` case is
`decay-copy(E)`; sized subranges keep their stored size. -/
example : (viewsDrop true ⟨.repeatView, true, false⟩).toOption = some .decayCopy ∧
    (viewsDrop true ⟨.subrange true, true, true⟩).toOption = some .subrangeSizedSuffix ∧
    (viewsDrop true ⟨.subrange false, true, true⟩).toOption = some .sameTypeSuffix ∧
    (viewsDrop false ⟨.other, true, true⟩).toOption = none := by decide

/-! ## [range.drop.view] -/

/-- [range.drop.view] (synopsis): the exposition-only members
`V base_ = V()` and `range_difference_t<V> count_ = 0`, together with the
cached result of `begin()` that [range.drop.view]/4 requires. -/
structure DropView (I S E : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `count_`. -/
  count_ : Int := 0
  /-- The cache of [range.drop.view]/4. -/
  cache : NonPropCache I := ⟨none⟩

namespace DropView

variable {I S E : Type}

/-- [range.drop.view] (synopsis): the template requires `view<V>`; the
defaulted default constructor requires `default_initializable<V>`. -/
def defaultCtorUsable (vt : ViewType) : Bool := vt.defaultInit

/-- [range.drop.view]/1–2: `drop_view(V base, range_difference_t<V> count)`.
*Preconditions*: `count >= 0` is `true` (otherwise undefined behavior).
*Effects*: initializes `base_` with `std::move(base)` and `count_` with
`count`. -/
def ctor (base : Rng I S E) (count : Int) : Outcome (DropView I S E) :=
  if 0 ≤ count then .ok { base_ := base, count_ := count } else .ub

/-- [range.drop.view]/1: construction is defined exactly when
`count >= 0`. -/
theorem ctor_defined_iff (b : Rng I S E) (count : Int) :
    (ctor b count).isDefined = decide (0 ≤ count) := by
  unfold ctor; split <;> simp_all [Outcome.isDefined, Outcome.ub]

/-- [range.drop.view] (synopsis): `base()` returns `base_` (copy for
`const &`, requiring `copy_constructible<V>`; move for `&&`). -/
def base (v : DropView I S E) : Rng I S E := v.base_

/-- [range.drop.view] (synopsis): usability of the `base()` overloads. -/
def baseUsable (vt : ViewType) (objCat : ValueCategory) : Bool :=
  if objCat = .lvalue then vt.copyConstructible else true

/-- [range.drop.view]: `random_access_range<const V> && sized_range<const V>`. -/
def constRandomAccessSized (vt : ViewType) : Bool :=
  match vt.const with
  | some c => c.models .randomAccess && c.sized
  | none => false

/-- [range.drop.view]/3 (declarations): the non-const `begin()` requires
`!(simple-view<V> && random_access_range<const V> && sized_range<const V>)`;
`begin() const` requires
`random_access_range<const V> && sized_range<const V>`. -/
def hasBegin (c : Bool) (vt : ViewType) : Bool :=
  if c then constRandomAccessSized vt else !(vt.simple && constRandomAccessSized vt)

/-- [range.drop.view]/3: the constraints of the two `begin` overloads are
never both unsatisfied. -/
theorem hasBegin_total (vt : ViewType) : hasBegin false vt = true ∨ hasBegin true vt = true := by
  unfold hasBegin; cases vt.simple <;> cases constRandomAccessSized vt <;> simp

/-- [range.drop.view] (synopsis): the non-const `end()` requires
`!simple-view<V>`; `end() const` requires `range<const V>`. -/
def hasEnd (c : Bool) (vt : ViewType) : Bool :=
  if c then vt.const.isSome else !vt.simple

/-- [range.drop.view]/3–4: the non-const `begin()`. *Returns*:
`ranges::next(ranges::begin(base_), count_, ranges::end(base_))`.
*Remarks*: when `drop_view` models `forward_range` (`forward`), this (first)
overload caches the result within the view for use on subsequent calls.
Returns the iterator and the new state of the view. -/
def begin (forward : Bool) (v : DropView I S E) : I × DropView I S E :=
  match v.cache.val with
  | some c => (c, v)
  | none =>
    let i := v.base_.nextBounded v.base_.begin v.count_.toNat
    (i, if forward then { v with cache := ⟨some i⟩ } else v)

/-- [range.drop.view]/3: `begin() const`. *Returns*:
`ranges::next(ranges::begin(base_), count_, ranges::end(base_))`; only the
first overload caches ([range.drop.view]/4). -/
def beginConst (v : DropView I S E) : I := v.base_.nextBounded v.base_.begin v.count_.toNat

/-- [range.drop.view] (synopsis): `end()` returns `ranges::end(base_)`. -/
def end_ (v : DropView I S E) : S := v.base_.end_

/-- [range.drop.view] (synopsis): `size()` requires `sized_range<V>` (const:
`sized_range<const V>`); `reserve_hint()` requires
`approximately_sized_range` likewise. -/
def sizeRequires (c : Bool) (vt : ViewType) : Bool :=
  match vt.maybeConst c with
  | some b => b.sized
  | none => false

/-- [range.drop.view] (synopsis): see `sizeRequires`. -/
def reserveHintRequires (c : Bool) (vt : ViewType) : Bool :=
  match vt.maybeConst c with
  | some b => b.approxSized
  | none => false

/-- [range.drop.view] (synopsis): `size()`: with `s = ranges::size(base_)`
and `c = static_cast<decltype(s)>(count_)`, returns `s < c ? 0 : s - c`.
`count_ ≥ 0` by [range.drop.view]/1 and its conversion is assumed
value-preserving. -/
def size (rsize : Nat) (v : DropView I S E) : Nat :=
  let c := v.count_.toNat
  if rsize < c then 0 else rsize - c

/-- [range.drop.view] (synopsis): `reserve_hint()`: with
`s = static_cast<range_difference_t>(ranges::reserve_hint(base_))`, returns
*to-unsigned-like*`(s < count_ ? 0 : s - count_)`. -/
def reserveHint (hint : Nat) (v : DropView I S E) : Nat :=
  let s : Int := hint
  (if s < v.count_ then 0 else s - v.count_).toNat

/-- The invariant of the cache of [range.drop.view]/4: a cached value is the
result `begin()` would compute. -/
def CacheValid (v : DropView I S E) : Prop :=
  ∀ c, v.cache.val = some c → c = v.base_.nextBounded v.base_.begin v.count_.toNat

/-- [range.drop.view]/2: a newly constructed view has a valid (empty)
cache. -/
theorem ctor_cacheValid (b : Rng I S E) (count : Int) (v : DropView I S E)
    (h : ctor b count = .ok v) : v.CacheValid := by
  unfold ctor at h
  split at h
  · cases h; intro c hc; simp at hc
  · simp [Outcome.ub] at h

/-- [range.drop.view]/3: with a valid cache both overloads return
`ranges::next(ranges::begin(base_), count_, ranges::end(base_))`. -/
theorem begin_returns (fw : Bool) (v : DropView I S E) (hc : v.CacheValid) :
    (begin fw v).1 = beginConst v := by
  unfold begin
  cases h : v.cache.val with
  | none => rfl
  | some c => exact hc c h

/-- [range.drop.view]/4: for a forward range, `begin()` leaves the result
cached, a later call returns it from the cache, and the cache stays
valid. -/
theorem begin_caches (v : DropView I S E) (hc : v.CacheValid) :
    (begin true v).2.cache.val = some (begin true v).1 ∧
    begin true (begin true v).2 = begin true v ∧
    (begin true v).2.CacheValid := by
  unfold begin
  cases h : v.cache.val with
  | none =>
    refine ⟨rfl, by simp, ?_⟩
    intro c hc'; simp at hc'; exact hc'.symm
  | some c => exact ⟨h, by simp [h], hc⟩

/-- The range a `drop_view` with count `n` presents: `begin()` is
`ranges::next(ranges::begin(base_), count_, ranges::end(base_))`
([range.drop.view]/3) and `end()` is `ranges::end(base_)`; iterators are
those of the base. -/
def rng (b : Rng I S E) (n : Nat) : Rng I S E := { b with begin := b.nextBounded b.begin n }

/-- [range.drop.overview]: The range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (n : Nat) : (rng b n).Finite :=
  ⟨fin.dist, fin.step⟩

/-- [range.drop.overview]/1: `drop_view` produces a view excluding the first
`N` elements from another view, or an empty range if the adapted view
contains fewer than `N` elements. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (n : Nat) :
    (rng b n).toList (rngFinite b fin n) = (b.toList fin).drop n :=
  (Rng.listFrom_withBegin b fin _ _).trans (Rng.listFrom_nextBounded b fin n b.begin)

/-- [range.drop.overview]/1: the view is empty if the adapted view contains
fewer than `N` elements. -/
theorem toList_rng_nil (b : Rng I S E) (fin : b.Finite) (n : Nat)
    (h : (b.toList fin).length ≤ n) : (rng b n).toList (rngFinite b fin n) = [] := by
  rw [toList_rng, List.drop_of_length_le h]

/-- [range.drop.view] (synopsis): `size()` is the number of elements of the
view when `ranges::size(base_)` is the number of elements of the base. -/
theorem size_eq_length (v : DropView I S E) (fin : v.base_.Finite) :
    size (v.base_.toList fin).length v =
      ((rng v.base_ v.count_.toNat).toList (rngFinite _ fin _)).length := by
  rw [toList_rng, List.length_drop, size]
  split <;> omega

/-- [range.drop.overview]/3 (example): `views::iota(0) | views::take(10) |
views::drop(5)` prints `5 6 7 8 9`. -/
def exampleDrop : List Nat :=
  (rng (Rng.ofList ((List.range 20).take 10)) 5).toList (rngFinite _ (Rng.ofListFinite _) _)

#guard exampleDrop = [5, 6, 7, 8, 9]
#guard (begin true (⟨Rng.ofList [0, 1, 2], 5, ⟨none⟩⟩ : DropView Nat Nat Nat)).1 = 3
#guard size 10 (⟨Rng.ofList (List.range 10), 5, ⟨none⟩⟩ : DropView Nat Nat Nat) = 5
#guard size 3 (⟨Rng.ofList (List.range 3), 5, ⟨none⟩⟩ : DropView Nat Nat Nat) = 0

end DropView

/-! ## [range.drop.while.view] -/

/-- [range.drop.while.view] (synopsis): the template is constrained by
`view<V>`, `input_range<V>`, `is_object_v<Pred>` and
`indirect_unary_predicate<const Pred, iterator_t<V>>`. -/
def DropWhileView.templateConstraint (isView inputRange indirectUnaryPredicate : Bool)
    (pred : CppType) : Bool :=
  isView && inputRange && pred.isObjectType && indirectUnaryPredicate

/-- [range.drop.while.view] (synopsis): the exposition-only members
`V base_ = V()` and *movable-box*`<Pred> pred_`, together with the cached
result of `begin()` that [range.drop.while.view]/5 requires. -/
structure DropWhileView (I S E : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `pred_`. -/
  pred_ : MovableBox (E → Bool)
  /-- The cache of [range.drop.while.view]/5. -/
  cache : NonPropCache I := ⟨none⟩

namespace DropWhileView

variable {I S E : Type}

/-- [range.drop.while.view] (synopsis): the defaulted default constructor
requires `default_initializable<V> && default_initializable<Pred>`. -/
def defaultCtorUsable (vt : ViewType) (predDefaultInit : Bool) : Bool :=
  vt.defaultInit && predDefaultInit

/-- [range.drop.while.view]/1 *Effects*: `drop_while_view(V base, Pred
pred)` initializes `base_` with `std::move(base)` and `pred_` with
`std::move(pred)`. -/
def ctor (base : Rng I S E) (pred : E → Bool) : DropWhileView I S E :=
  { base_ := base, pred_ := some pred }

/-- [range.drop.while.view] (synopsis): `base()` returns `base_` (copy for
`const &`, requiring `copy_constructible<V>`; move for `&&`). -/
def base (v : DropWhileView I S E) : Rng I S E := v.base_

/-- [range.drop.while.view]/2 *Effects*: `pred()` is equivalent to
`return *pred_;` (undefined if the box has no value). -/
def pred (v : DropWhileView I S E) : Outcome (E → Bool) :=
  match v.pred_ with
  | some p => .ok p
  | none => .ub

/-- [range.drop.while.view]/3–5: `begin()`. *Preconditions*:
`pred_.has_value()` is `true` (otherwise undefined behavior). *Returns*:
`ranges::find_if_not(base_, cref(*pred_))`. *Remarks*: when
`drop_while_view` models `forward_range` (`forward`), the first call caches
the result within the view for use on subsequent calls. Returns the
iterator and the new state of the view. -/
def begin (forward : Bool) (v : DropWhileView I S E) (fin : v.base_.Finite) :
    Outcome (I × DropWhileView I S E) :=
  match v.pred_ with
  | none => .ub
  | some p =>
    match v.cache.val with
    | some c => .ok (c, v)
    | none =>
      let i := v.base_.findIfNot fin p v.base_.begin
      .ok (i, if forward then { v with cache := ⟨some i⟩ } else v)

/-- [range.drop.while.view] (synopsis): `end()` returns
`ranges::end(base_)`. -/
def end_ (v : DropWhileView I S E) : S := v.base_.end_

/-- The invariant of the cache of [range.drop.while.view]/5: a cached value
is the result `begin()` would compute. -/
def CacheValid (v : DropWhileView I S E) (fin : v.base_.Finite) : Prop :=
  ∀ c, v.cache.val = some c →
    ∃ p, v.pred_ = some p ∧ c = v.base_.findIfNot fin p v.base_.begin

/-- [range.drop.while.view]/1: a newly constructed view has a valid (empty)
cache. -/
theorem ctor_cacheValid (b : Rng I S E) (p : E → Bool) (fin : b.Finite) :
    (ctor b p).CacheValid fin := by
  intro c h; simp [ctor] at h

/-- [range.drop.while.view]/3: `begin()` is undefined exactly when `pred_`
has no value. -/
theorem begin_defined_iff (fw : Bool) (v : DropWhileView I S E) (fin : v.base_.Finite) :
    (begin fw v fin).isDefined = v.pred_.isSome := by
  unfold begin
  cases v.pred_ with
  | none => rfl
  | some p => cases v.cache.val <;> rfl

/-- [range.drop.while.view]/4: with a valid cache, `begin()` returns
`ranges::find_if_not(base_, cref(*pred_))`, leaving `base_` and `pred_`
unchanged. -/
theorem begin_returns (fw : Bool) (v : DropWhileView I S E) (fin : v.base_.Finite)
    (hc : v.CacheValid fin) (p : E → Bool) (hp : v.pred_ = some p) :
    ∃ v', begin fw v fin = .ok (v.base_.findIfNot fin p v.base_.begin, v') ∧
      v'.base_ = v.base_ ∧ v'.pred_ = v.pred_ := by
  unfold begin
  rw [hp]
  cases hcache : v.cache.val with
  | none => cases fw <;> exact ⟨_, rfl, rfl, by simp [hp]⟩
  | some c =>
    obtain ⟨q, hq, rfl⟩ := hc c hcache
    rw [hp] at hq; cases hq
    exact ⟨v, rfl, rfl, hp⟩

/-- [range.drop.while.view]/5: for a forward range, the first call of
`begin()` leaves its result cached and subsequent calls return it. -/
theorem begin_caches (v : DropWhileView I S E) (fin : v.base_.Finite)
    (p : E → Bool) (hp : v.pred_ = some p) :
    ∃ i v', begin true v fin = .ok (i, v') ∧ v'.cache.val = some i ∧
      ∀ fin', begin true v' fin' = .ok (i, v') := by
  unfold begin
  rw [hp]
  cases hcache : v.cache.val with
  | none =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro fin'; simp [hp]
  | some c =>
    refine ⟨_, _, rfl, hcache, ?_⟩
    intro fin'; simp [hp, hcache]

/-- The range a `drop_while_view` with predicate `p` presents: `begin()` is
`ranges::find_if_not(base_, pred)` ([range.drop.while.view]/4) and `end()`
is `ranges::end(base_)`; iterators are those of the base. -/
def rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) : Rng I S E :=
  { b with begin := b.findIfNot fin p b.begin }

/-- [range.drop.while.overview]: The range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (p : E → Bool) : (rng b fin p).Finite :=
  ⟨fin.dist, fin.step⟩

/-- [range.drop.while.overview]/1: `drop_while_view` produces a view of the
range `[ranges::find_if_not(r, pred), ranges::end(r))`: the elements of `r`
without the longest prefix satisfying `pred`. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    (rng b fin p).toList (rngFinite b fin p) = (b.toList fin).dropWhile p :=
  (Rng.listFrom_withBegin b fin _ _).trans (Rng.listFrom_findIfNot b fin p b.begin)

/-- [range.take.while.overview]/1, [range.drop.while.overview]/1: the
`take_while_view` and the `drop_while_view` of the same range and predicate
split the range in two. -/
theorem takeWhile_append_dropWhile (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    (TakeWhileView.rng b p).toList (TakeWhileView.rngFinite b fin p) ++
      (rng b fin p).toList (rngFinite b fin p) = b.toList fin := by
  rw [TakeWhileView.toList_rng, toList_rng]
  exact List.takeWhile_append_dropWhile

/-- [range.drop.while.overview]/3 (example): dropping the leading invisible
characters of `"  \t   \t   \t   hello there"` prints `hello there` with no
leading space. -/
def exampleSkipWs : String :=
  let source := "  \t   \t   \t   hello there".toList
  String.ofList ((rng (Rng.ofList source) (Rng.ofListFinite _)
    (fun x => x == ' ' || x == '\t')).toList (rngFinite _ _ _))

#guard exampleSkipWs = "hello there"

/-- [range.drop.while.overview]: The same example through `views::drop_while(E, F)` =
`drop_while_view(E, F)` and the member `begin()`: the first visible
character is at position 14. -/
def exampleSkipWsBegin : Option Nat :=
  let source := "  \t   \t   \t   hello there".toList
  let v := adaptorCall (fun (l : List Char) => Rng.ofList l) ctor source
    (fun x => x == ' ' || x == '\t')
  (begin true v (Rng.ofListFinite source)).toOption.map (·.1)

#guard exampleSkipWsBegin = some 14

end DropWhileView

end CppStd.Ranges.Part03
