import CppStd.Ranges.Part08.Basic

/-!
# [range.cache.latest] Cache latest view

Abstract state: the underlying view `base_` is a sequence together with a
ghost counter of how many times an underlying iterator has been
dereferenced (`*current_`), which makes "the element does not have to be
recomputed on repeated access" ([range.cache.latest.overview]/1) a statement
about the model.  `cache_` is the *non-propagating-cache* of the view.
Because the iterator holds `parent_`, a pointer to the view, operations on
the iterator take and return the view state.
-/

namespace CppStd.Ranges.Part08

/-- [range.cache.latest.view] synopsis: a value of the exposition-only type
`cache-t = conditional_t<is_reference_v<range_reference_t<V>>,
add_pointer_t<range_reference_t<V>>, range_reference_t<V>>`. -/
inductive CacheT (α : Type) where
  /-- `range_reference_t<V>` is a reference: a pointer to the element,
  i.e. the position of the element in the underlying sequence. -/
  | pointer (pos : Int)
  /-- Otherwise: the prvalue produced by `*current_`, stored by value. -/
  | value (a : α)
  deriving Repr, DecidableEq

/-- [range.cache.latest.view] synopsis: the exposition-only members `base_`
and `cache_` (a *non-propagating-cache*`<cache-t>`, [range.nonprop.cache],
an optional-like object), and the ghost counter `derefCount` of evaluations
of `*current_` on the underlying range. -/
structure CacheLatestView (α : Type) where
  base : List α
  cache : Option (CacheT α) := none
  derefCount : Nat := 0
  deriving Repr, DecidableEq

/-- [range.cache.latest.iterator] synopsis: the exposition-only member
`current_` (as an offset into `parent_->base_`); `parent_` is represented
by threading the view through the operations. -/
structure CacheLatestIterator where
  current : Int
  deriving Repr, DecidableEq

/-- [range.cache.latest.sentinel] synopsis: the exposition-only member
`end_ = sentinel_t<V>()` (as an offset). -/
structure CacheLatestSentinel where
  end_ : Int := 0
  deriving Repr, DecidableEq, Inhabited

namespace CacheLatestView

variable {α : Type}

/-- [range.cache.latest.view]/1 *Effects*: initializes `base_` with
`std::move(base)`; `cache_` is default-initialized (empty). -/
def ctor (base : List α) : CacheLatestView α := { base := base }

/-- [range.cache.latest.view] synopsis: `base()` returns `base_` (copy for
`const &`, move for `&&`). -/
def getBase (v : CacheLatestView α) : List α := v.base

/-- [range.cache.latest.view]/2 *Effects* of `begin()`:
`return iterator(*this);` with [range.cache.latest.iterator]/1:
initializes `current_` with `ranges::begin(parent.base_)` and `parent_`
with `addressof(parent)`. -/
def begin (_v : CacheLatestView α) : CacheLatestIterator := ⟨0⟩

/-- [range.cache.latest.view]/3 *Effects* of `end()`:
`return sentinel(*this);` with [range.cache.latest.sentinel]/1:
initializes `end_` with `ranges::end(parent.base_)`. -/
def end_ (v : CacheLatestView α) : CacheLatestSentinel := ⟨v.base.length⟩

/-- [range.cache.latest.view]/4 *Effects* of `size()`:
`return ranges::size(base_);`. -/
def size (v : CacheLatestView α) : Nat := v.base.length

/-- [range.cache.latest.view]/5 *Effects* of `reserve_hint()`:
`return ranges::reserve_hint(base_);` — `hint` is the value of
`ranges::reserve_hint` for the underlying range ([range.prim.size.hint]). -/
def reserveHint (_v : CacheLatestView α) (hint : Nat) : Nat := hint

/-- [range.cache.latest.view]/4–5, [range.prim.size.hint]: for a sized
underlying range `reserve_hint()` and `size()` agree. -/
theorem reserveHint_of_sized (v : CacheLatestView α) : v.reserveHint v.base.length = v.size :=
  rfl

/-- [range.cache.latest.view] synopsis: members with a
*requires-clause*. -/
inductive Member where
  | defaultCtor | baseConstRef | baseRvalue | begin | end_
  | sizeNonConst | sizeConst | reserveHintNonConst | reserveHintConst
  deriving Repr, DecidableEq

/-- [range.cache.latest.view] synopsis: the *requires-clause* of each
member.  `begin()` and `end()` have no `const` overloads. -/
def Member.available (V : ViewType) : Member → Bool
  | .defaultCtor => V.defaultInitializable
  | .baseConstRef => V.copyConstructible
  | .baseRvalue | .begin | .end_ => true
  | .sizeNonConst => V.nonConst.sized
  | .sizeConst => (V.const?.map (·.sized)).getD false
  | .reserveHintNonConst => V.nonConst.approximatelySized
  | .reserveHintConst => (V.const?.map (·.approximatelySized)).getD false

/-- [range.cache.latest.view] synopsis:
`template<input_range V> requires view<V>`. -/
def classConstraints (V : ViewType) (isView : Bool) : Bool := V.nonConst.input && isView

/-- [range.cache.latest.view] synopsis: the deduction guide
`cache_latest_view(R&&) -> cache_latest_view<views::all_t<R>>`. -/
def deductionGuide (isView isLvalue : Bool) : AllT := allT isView isLvalue

end CacheLatestView

/-- [range.cache.latest.overview]/2: `views::cache_latest(E)` is
expression-equivalent to `cache_latest_view(E)`. -/
def viewsCacheLatest {α : Type} (e : List α) : CacheLatestView α := .ctor e

namespace CacheLatestIterator

variable {α : Type}

/-- [range.cache.latest.iterator]/1 *Effects* of the exposition-only
constructor: initializes `current_` with `ranges::begin(parent.base_)` and
`parent_` with `addressof(parent)`. -/
def ofParent (_parent : CacheLatestView α) : CacheLatestIterator := ⟨0⟩

/-- [range.cache.latest.iterator]/2–3 *Returns* of `base()`:
`std::move(current_)` (`&&`) / `current_` (`const &`). -/
def base (i : CacheLatestIterator) : Int := i.current

/-- [range.cache.latest.iterator] synopsis:
`using iterator_concept = input_iterator_tag;`. -/
def iteratorConcept : IteratorTag := .input

/-- [range.cache.latest.iterator]/4 *Effects* of `operator++()`:
`parent_->cache_.reset(); ++current_; return *this;`.
/5: `operator++(int)` is equivalent to `++*this`. -/
def inc (v : CacheLatestView α) (i : CacheLatestIterator) :
    CacheLatestView α × CacheLatestIterator :=
  ({ v with cache := none }, ⟨advance i.current 1⟩)

/-- [range.cache.latest.iterator]/6: `**parent_->cache_` /
`*parent_->cache_` — reading the cached element; no `*current_` is
evaluated. -/
def readCache (v : CacheLatestView α) : CacheT α → Option α
  | .pointer pos => derefAt v.base pos
  | .value a => some a

/-- [range.cache.latest.iterator]/6 *Effects* of `operator*`:
```
if constexpr (is_reference_v<range_reference_t<V>>) {
  if (!parent_->cache_) parent_->cache_ = addressof(as-lvalue(*current_));
  return **parent_->cache_;
} else {
  if (!parent_->cache_) parent_->cache_.emplace-deref(current_);
  return *parent_->cache_;
}
```
Returns the new view state and the element; `none` if `current_` is not
dereferenceable.  Each evaluation of `*current_` bumps `derefCount`. -/
def deref (isReference : Bool) (v : CacheLatestView α) (i : CacheLatestIterator) :
    Option (CacheLatestView α × α) :=
  match v.cache with
  | some c => (readCache v c).map fun a => (v, a)
  | none =>
    (derefAt v.base i.current).map fun a =>
      ({ v with
          cache := some (if isReference then .pointer i.current else .value a),
          derefCount := v.derefCount + 1 }, a)

/-- [range.cache.latest.iterator]/7 *Effects* of `iter_move(i)`:
`return ranges::iter_move(i.current_);` — this evaluates on the underlying
iterator, not the cache. -/
def iterMove (v : CacheLatestView α) (i : CacheLatestIterator) : Option α :=
  derefAt v.base i.current

/-- [range.cache.latest.iterator] synopsis: `iter_move` is
`noexcept(noexcept(ranges::iter_move(i.current_)))`. -/
def iterMoveNoexcept (V : RangeConcepts) : Bool := V.nothrowIterMove

/-- [range.cache.latest.iterator]/8 *Effects* of `iter_swap(x, y)`:
`ranges::iter_swap(x.current_, y.current_)`; the cache is not touched. -/
def iterSwap (v : CacheLatestView α) (x y : CacheLatestIterator) : Option (CacheLatestView α) :=
  (iterSwapAt v.base x.current y.current).map fun b => { v with base := b }

/-- [range.cache.latest.iterator] synopsis: `iter_swap` is
`noexcept(noexcept(ranges::iter_swap(x.current_, y.current_)))` and
requires `indirectly_swappable<iterator_t<V>>`. -/
def iterSwapNoexcept (V : RangeConcepts) : Bool := V.nothrowIterSwap

/-- [range.cache.latest.iterator] synopsis: the *requires-clause* of
`iter_swap`. -/
def iterSwapAvailable (V : RangeConcepts) : Bool := V.indirectlySwappable

/-- [range.cache.latest.iterator] synopsis: `difference_type`,
`value_type` and `iterator_concept`; the iterator is move-only
(`iterator(iterator&&) = default`, no copy operations). -/
structure AssociatedTypes where
  differenceType : QualType
  valueType : QualType
  iteratorConcept : IteratorTag
  copyable : Bool

/-- [range.cache.latest.iterator] synopsis: the associated types in terms
of `range_difference_t<V>` and `range_value_t<V>`. -/
def associatedTypes (rangeDifferenceT rangeValueT : QualType) : AssociatedTypes :=
  { differenceType := rangeDifferenceT, valueType := rangeValueT,
    iteratorConcept := iteratorConcept, copyable := false }

/-! ### Derived properties -/

/-- [range.cache.latest.overview]/1, [range.cache.latest.iterator]/6:
after a successful `operator*`, the cache is engaged. -/
theorem deref_cache_isSome (r : Bool) (v v' : CacheLatestView α) (i : CacheLatestIterator)
    (a : α) (h : deref r v i = some (v', a)) : v'.cache.isSome = true := by
  unfold deref at h
  split at h
  · rename_i c hc
    cases hr : readCache v c <;> simp [hr] at h
    obtain ⟨rfl, _⟩ := h; simp [hc]
  · cases hd : derefAt v.base i.current <;> simp [hd] at h
    obtain ⟨rfl, _⟩ := h; simp

/-- [range.cache.latest.overview]/1: the element "does not have to be
recomputed on repeated access": a second `operator*` on the same iterator
(with no intervening `++` or modification of the underlying sequence)
returns the same element, leaves the view unchanged, and in particular
performs no further `*current_`. -/
theorem deref_deref (r : Bool) (v v' : CacheLatestView α) (i : CacheLatestIterator) (a : α)
    (h : deref r v i = some (v', a)) (hc : v.cache = none) :
    deref r v' i = some (v', a) := by
  unfold deref at h
  simp only [hc] at h
  cases hd : derefAt v.base i.current with
  | none => simp [hd] at h
  | some b =>
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases r <;> simp [deref, readCache, hd]

/-- [range.cache.latest.iterator]/6: `operator*` evaluates `*current_` at
most once per call, and not at all when the cache is engaged. -/
theorem deref_derefCount (r : Bool) (v v' : CacheLatestView α) (i : CacheLatestIterator)
    (a : α) (h : deref r v i = some (v', a)) :
    v'.derefCount = if v.cache.isSome then v.derefCount else v.derefCount + 1 := by
  unfold deref at h
  split at h
  · rename_i c hc
    cases hr : readCache v c <;> simp [hr] at h
    obtain ⟨rfl, _⟩ := h; simp [hc]
  · rename_i hc
    cases hd : derefAt v.base i.current <;> simp [hd] at h
    obtain ⟨rfl, _⟩ := h; simp [hc]

/-- [range.cache.latest.iterator]/6: with an empty cache `operator*`
yields the element denoted by `current_`. -/
theorem deref_eq_derefAt (r : Bool) (v v' : CacheLatestView α) (i : CacheLatestIterator)
    (a : α) (h : deref r v i = some (v', a)) (hc : v.cache = none) :
    derefAt v.base i.current = some a := by
  unfold deref at h
  simp only [hc] at h
  cases hd : derefAt v.base i.current <;> simp [hd] at h
  rw [h.2]

/-- [range.cache.latest.iterator]/4: `operator++` resets the cache and does
not dereference the underlying iterator. -/
theorem inc_spec (v : CacheLatestView α) (i : CacheLatestIterator) :
    (inc v i).1.cache = none ∧ (inc v i).1.derefCount = v.derefCount ∧
      (inc v i).1.base = v.base ∧ (inc v i).2.current = i.current + 1 := by
  simp [inc, advance]

end CacheLatestIterator

namespace CacheLatestSentinel

variable {α : Type}

/-- [range.cache.latest.sentinel]/1 *Effects* of the exposition-only
constructor: initializes `end_` with `ranges::end(parent.base_)`. -/
def ofParent (parent : CacheLatestView α) : CacheLatestSentinel := ⟨parent.base.length⟩

/-- [range.cache.latest.sentinel]/2 *Returns* of `base()`: `end_`. -/
def base (s : CacheLatestSentinel) : Int := s.end_

/-- [range.cache.latest.sentinel]/3 *Returns* of `x == y`:
`x.current_ == y.end_`. -/
def eq (x : CacheLatestIterator) (y : CacheLatestSentinel) : Bool := x.current == y.end_

/-- [range.cache.latest.sentinel]/4 *Returns* of `x - y` (iterator minus
sentinel): `x.current_ - y.end_`. -/
def iteratorMinus (x : CacheLatestIterator) (y : CacheLatestSentinel) : Int :=
  x.current - y.end_

/-- [range.cache.latest.sentinel]/5 *Returns* of `x - y` (sentinel minus
iterator): `x.end_ - y.current_`. -/
def minusIterator (x : CacheLatestSentinel) (y : CacheLatestIterator) : Int :=
  x.end_ - y.current

/-- [range.cache.latest.sentinel] synopsis: both `operator-` overloads
require `sized_sentinel_for<sentinel_t<V>, iterator_t<V>>`. -/
def minusAvailable (V : RangeConcepts) : Bool := V.sizedSentinel

/-- [range.cache.latest.sentinel]/4–5: the two differences are opposite
([iterator.concept.sizedsentinel]). -/
theorem minus_antisymm (x : CacheLatestIterator) (y : CacheLatestSentinel) :
    iteratorMinus x y = -minusIterator y x := by
  simp only [iteratorMinus, minusIterator]; omega

/-- [range.cache.latest.sentinel]/3–4: an iterator equals the sentinel iff
their difference is zero. -/
theorem eq_iff_minus_zero (x : CacheLatestIterator) (y : CacheLatestSentinel) :
    eq x y = true ↔ iteratorMinus x y = 0 := by
  simp only [eq, iteratorMinus, beq_iff_eq]; omega

end CacheLatestSentinel

namespace CacheLatestView

variable {α : Type}

/-- [range.cache.latest.overview]/1: traverse the view from `it`,
dereferencing each element `reps` times before incrementing; returns the
final view state and the elements seen (one per position). -/
def traverse (isReference : Bool) (reps : Nat) :
    Nat → CacheLatestView α → CacheLatestIterator → CacheLatestView α × List α
  | 0, v, _ => (v, [])
  | fuel + 1, v, it =>
    if CacheLatestSentinel.eq it v.end_ then (v, [])
    else
      let v' := (List.range reps).foldl
        (fun w _ => match CacheLatestIterator.deref isReference w it with
          | some (w', _) => w'
          | none => w) v
      match CacheLatestIterator.deref isReference v' it with
      | some (v'', a) =>
        let (w, it') := CacheLatestIterator.inc v'' it
        let (w', as) := traverse isReference reps fuel w it'
        (w', a :: as)
      | none => (v', [])

end CacheLatestView

/-! ## Checks -/

section Examples

/-- A sample underlying sequence. -/
def cacheExample : CacheLatestView Nat := viewsCacheLatest [10, 20, 30]

#guard cacheExample.size == 3
#guard cacheExample.end_ == ⟨3⟩
-- The elements are those of the underlying sequence, by value or by pointer.
#guard (cacheExample.traverse false 0 3 cacheExample.begin).2 == [10, 20, 30]
#guard (cacheExample.traverse true 0 3 cacheExample.begin).2 == [10, 20, 30]
-- Dereferencing each element five more times evaluates `*current_` only once per element.
#guard (cacheExample.traverse false 5 3 cacheExample.begin).1.derefCount == 3
#guard (cacheExample.traverse true 5 3 cacheExample.begin).1.derefCount == 3
-- [range.cache.latest.iterator]/6: the two forms of the cache.
#guard (CacheLatestIterator.deref true cacheExample ⟨1⟩).map (·.1.cache)
  == some (some (.pointer 1))
#guard (CacheLatestIterator.deref false cacheExample ⟨1⟩).map (·.1.cache)
  == some (some (.value 20))
#guard (CacheLatestIterator.deref false cacheExample ⟨3⟩).isNone
-- [range.cache.latest.iterator]/4: `++` resets the cache.
#guard ((CacheLatestIterator.deref false cacheExample ⟨0⟩).map
  fun p => (CacheLatestIterator.inc p.1 ⟨0⟩).1.cache) == some none
-- [range.cache.latest.sentinel]/3–5.
#guard CacheLatestSentinel.eq ⟨3⟩ cacheExample.end_
#guard !CacheLatestSentinel.eq ⟨2⟩ cacheExample.end_
#guard CacheLatestSentinel.iteratorMinus ⟨1⟩ cacheExample.end_ == -2
#guard CacheLatestSentinel.minusIterator cacheExample.end_ ⟨1⟩ == 2
-- [range.cache.latest.iterator]/8.
#guard (CacheLatestIterator.iterSwap cacheExample ⟨0⟩ ⟨2⟩).map (·.base) == some [30, 20, 10]

end Examples

end CppStd.Ranges.Part08
