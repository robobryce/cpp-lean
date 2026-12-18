import CppStd.Ranges.Part07.ChunkInput

/-!
# [range.chunk.view.fwd], [range.chunk.fwd.iter]
-/

namespace CppStd.Ranges.Part07

/-! ## [range.chunk.view.fwd] -/

/-- [range.chunk.view.fwd] synopsis: the exposition-only data members of the
partial specialization of `chunk_view<V>` for forward ranges: `base_`, `n_`. -/
structure FwdChunkView (α : Type) where
  base : List α
  n : Int
  deriving Repr, DecidableEq

/-- [range.chunk.fwd.iter] synopsis: the exposition-only data members of
`chunk_view<V>::iterator<Const>`: `current_`, `end_`, `n_ = 0`,
`missing_ = 0`.  The default member initializers value-initialize the
underlying iterator and sentinel. -/
structure ChunkIterator where
  current : Int := 0
  end_ : Int := 0
  n : Int := 0
  missing : Int := 0
  deriving Repr, DecidableEq

namespace ChunkIterator

/-- [range.chunk.fwd.iter]/2: `iterator(Parent* parent, iterator_t<Base> current,
range_difference_t<Base> missing = 0)` initializes `current_` with `current`,
`end_` with `ranges::end(parent->base_)`, `n_` with `parent->n_`, and
`missing_` with `missing`. -/
def ctor (parent : FwdChunkView α) (current : Int) (missing : Int := 0) : ChunkIterator :=
  { current := current, end_ := rend parent.base, n := parent.n, missing := missing }

end ChunkIterator

namespace FwdChunkView

/-- [range.chunk.view.fwd] synopsis: this specialization requires `view<V>`
and `forward_range<V>`. -/
def classConstraint (V : ViewType) : Bool := V.self.forward

/-- [range.chunk.view.fwd]/1–2: `chunk_view(V base, range_difference_t<V> n)`.
*Preconditions:* `n > 0`.  *Effects:* initializes `base_` with
`std::move(base)` and `n_` with `n`. -/
def ctor (base : List α) (n : Int) : Checked (FwdChunkView α) :=
  expects (n > 0) (.ok { base := base, n := n })

/-- [range.chunk.view.fwd] synopsis: `base() const &` requires
`copy_constructible<V>`; `base() &&` is unconstrained. -/
def baseConstraint (V : ViewType) (rvalueThis : Bool) : Bool :=
  rvalueThis || V.copyConstructible

/-- [range.chunk.view.fwd] synopsis: `base()` returns `base_`. -/
def getBase (v : FwdChunkView α) : List α := v.base

/-- [range.chunk.view.fwd] synopsis: `begin()` requires `!simple-view<V>`,
`begin() const` requires `forward_range<const V>`; likewise `end`. -/
def beginEndConstraint (V : ViewType) (Const : Bool) : Bool :=
  if Const then V.constModels (·.forward) else !V.simpleView

/-- [range.chunk.view.fwd] synopsis: `begin()` returns
`iterator<Const>(this, ranges::begin(base_))`. -/
def begin (v : FwdChunkView α) : ChunkIterator := ChunkIterator.ctor v (rbegin v.base)

/-- [range.chunk.view.fwd] synopsis: the body of `end()` for a `Base`
(= `V` or `const V`) modelling the concepts `c`:
```
if constexpr (common_range<Base> && sized_range<Base>) {
  auto missing = (n_ - ranges::distance(base_) % n_) % n_;
  return iterator<Const>(this, ranges::end(base_), missing);
} else if constexpr (common_range<Base> && !bidirectional_range<Base>) {
  return iterator<Const>(this, ranges::end(base_));
} else { return default_sentinel; }
``` -/
def endFor (c : RangeConcepts) (v : FwdChunkView α) : EndResult ChunkIterator Empty :=
  if c.common && c.sized then
    let missing := (v.n - (distance v.base).tmod v.n).tmod v.n
    .iterator (ChunkIterator.ctor v (rend v.base) missing)
  else if c.common && !c.bidirectional then
    .iterator (ChunkIterator.ctor v (rend v.base))
  else .defaultSentinel

/-- [range.chunk.view.fwd] synopsis: `end()` (`Const = false`) and
`end() const` (`Const = true`); `none` when the chosen `Base` is not a range. -/
def end_ (V : ViewType) (Const : Bool) (v : FwdChunkView α) :
    Option (EndResult ChunkIterator Empty) :=
  (V.maybeConst Const).map (endFor · v)

/-- [range.chunk.view.fwd] synopsis: `size()` requires `sized_range<V>`
(resp. `sized_range<const V>`). -/
def sizeConstraint (V : ViewType) (Const : Bool) : Bool := V.models Const (·.sized)

/-- [range.chunk.view.fwd]/3: `size()`: equivalent to
`return to-unsigned-like(div-ceil(ranges::distance(base_), n_));`. -/
def size (w : Nat) (v : FwdChunkView α) : Nat :=
  toUnsignedLike w (divCeil (distance v.base) v.n)

/-- [range.chunk.view.fwd] synopsis: `reserve_hint()` requires
`approximately_sized_range<V>` (resp. of `const V`). -/
def reserveHintConstraint (V : ViewType) (Const : Bool) : Bool :=
  V.models Const (·.approximatelySized)

/-- [range.chunk.view.fwd]/4: `reserve_hint()`: equivalent to
`auto s = static_cast<range_difference_t<…>>(ranges::reserve_hint(base_));
return to-unsigned-like(div-ceil(s, n_));`; `hint` is `s`. -/
def reserveHint (w : Nat) (hint : Int) (v : FwdChunkView α) : Nat :=
  toUnsignedLike w (divCeil hint v.n)

end FwdChunkView

/-! ## [range.chunk.fwd.iter] -/

namespace ChunkIterator

/-- [range.chunk.fwd.iter] synopsis: `iterator_category` is
`input_iterator_tag`. -/
def iteratorCategory : IterTag := .input

/-- [range.chunk.fwd.iter]/1: `iterator_concept` is
`random_access_iterator_tag` if *Base* models `random_access_range`,
otherwise `bidirectional_iterator_tag` if it models `bidirectional_range`,
otherwise `forward_iterator_tag`. -/
def iteratorConcept (base : RangeConcepts) : IterTag := iteratorConceptRAB base

/-- [range.chunk.fwd.iter] synopsis: the converting constructor requires
`Const && convertible_to<iterator_t<V>, iterator_t<Base>> &&
convertible_to<sentinel_t<V>, sentinel_t<Base>>`. -/
def convConstraint (V : ViewType) (Const : Bool) : Bool :=
  Const && V.iterConvertibleToConst && V.sentConvertibleToConst

/-- [range.chunk.fwd.iter]/3: `iterator(iterator<!Const> i)` initializes
`current_` with `std::move(i.current_)`, `end_` with `std::move(i.end_)`,
`n_` with `i.n_`, and `missing_` with `i.missing_`. -/
def ofNonConst (i : ChunkIterator) : ChunkIterator :=
  { current := i.current, end_ := i.end_, n := i.n, missing := i.missing }

/-- [range.chunk.fwd.iter]/4: `base() const` returns `current_`. -/
def base (it : ChunkIterator) : Int := it.current

/-- [range.chunk.fwd.iter]/5–6: `operator*() const`.  *Preconditions:*
`current_ != end_`.  *Returns:* `views::take(subrange(current_, end_), n_)`. -/
def deref (it : ChunkIterator) : Checked Subrange :=
  expects (it.current ≠ it.end_) (pure (takeSubrange it.current it.end_ it.n))

/-- [range.chunk.fwd.iter]/7–8: `operator++()`.  *Preconditions:*
`current_ != end_`.  *Effects:* equivalent to
`missing_ = ranges::advance(current_, n_, end_); return *this;`. -/
def inc (it : ChunkIterator) : Checked ChunkIterator :=
  expects (it.current ≠ it.end_)
    (pure { it with current := (advanceBounded it.current it.n it.end_).1,
                    missing := (advanceBounded it.current it.n it.end_).2 })

/-- [range.chunk.fwd.iter] synopsis: the members and friends that require
`bidirectional_range<Base>` (`operator--`). -/
def bidirectionalConstraint (base : RangeConcepts) : Bool := base.bidirectional

/-- [range.chunk.fwd.iter]/9: `operator--()`: equivalent to
`ranges::advance(current_, missing_ - n_); missing_ = 0; return *this;`.
The unbounded `ranges::advance` ([range.iter.op.advance]/2) requires that
the iterator can be moved that far; here: not before `ranges::begin`. -/
def dec (it : ChunkIterator) : Checked ChunkIterator :=
  expects (0 ≤ it.current + (it.missing - it.n))
    (pure { it with current := it.current + (it.missing - it.n), missing := 0 })

/-- [range.chunk.fwd.iter] synopsis: the members and friends that require
`random_access_range<Base>` (`+=`, `-=`, `[]`, `<`, `>`, `<=`, `>=`, `+`, `-`). -/
def randomAccessConstraint (base : RangeConcepts) : Bool := base.randomAccess

/-- [range.chunk.fwd.iter]/10–11: `operator+=(difference_type x)`.
*Preconditions:* if `x` is positive,
`ranges::distance(current_, end_) > n_ * (x - 1)`.  *Effects:* equivalent to
```
if (x > 0) {
  ranges::advance(current_, n_ * (x - 1));
  missing_ = ranges::advance(current_, n_, end_);
} else if (x < 0) {
  ranges::advance(current_, n_ * x + missing_);
  missing_ = 0;
}
return *this;
```
For negative `x` the *Effects* imply the precondition of the unbounded
`ranges::advance` (note in /10). -/
def addAssign (it : ChunkIterator) (x : Int) : Checked ChunkIterator :=
  if 0 < x then
    expects (it.end_ - it.current > it.n * (x - 1))
      (let c := it.current + it.n * (x - 1)
       pure { it with current := (advanceBounded c it.n it.end_).1,
                      missing := (advanceBounded c it.n it.end_).2 })
  else if x < 0 then
    expects (0 ≤ it.current + (it.n * x + it.missing))
      (pure { it with current := it.current + (it.n * x + it.missing), missing := 0 })
  else pure it

/-- [range.chunk.fwd.iter]/12: `operator-=(difference_type x)`: equivalent
to `return *this += -x;`. -/
def subAssign (it : ChunkIterator) (x : Int) : Checked ChunkIterator := addAssign it (-x)

/-- [range.chunk.fwd.iter]/21: `operator+(i, n)` and `operator+(n, i)`:
equivalent to `auto r = i; r += n; return r;`. -/
def add (i : ChunkIterator) (n : Int) : Checked ChunkIterator := addAssign i n

/-- [range.chunk.fwd.iter]/22: `operator-(i, n)`: equivalent to
`auto r = i; r -= n; return r;`. -/
def sub (i : ChunkIterator) (n : Int) : Checked ChunkIterator := subAssign i n

/-- [range.chunk.fwd.iter]/13: `operator[](difference_type n) const` returns
`*(*this + n)`. -/
def index (it : ChunkIterator) (n : Int) : Checked Subrange := do
  let r ← add it n
  deref r

/-- [range.chunk.fwd.iter]/14: `operator==(x, y)` returns
`x.current_ == y.current_`. -/
def eq (x y : ChunkIterator) : Bool := x.current == y.current

/-- [range.chunk.fwd.iter]/15: `operator==(x, default_sentinel)` returns
`x.current_ == x.end_`. -/
def eqSentinel (x : ChunkIterator) : Bool := x.current == x.end_

/-- [range.chunk.fwd.iter]/16: `operator<(x, y)` returns
`x.current_ < y.current_`. -/
def lt (x y : ChunkIterator) : Bool := decide (x.current < y.current)

/-- [range.chunk.fwd.iter]/17: `operator>(x, y)`: equivalent to `return y < x;`. -/
def gt (x y : ChunkIterator) : Bool := lt y x

/-- [range.chunk.fwd.iter]/18: `operator<=(x, y)`: equivalent to
`return !(y < x);`. -/
def le (x y : ChunkIterator) : Bool := !lt y x

/-- [range.chunk.fwd.iter]/19: `operator>=(x, y)`: equivalent to
`return !(x < y);`. -/
def ge (x y : ChunkIterator) : Bool := !lt x y

/-- [range.chunk.fwd.iter] synopsis: `operator<=>` requires
`random_access_range<Base> && three_way_comparable<iterator_t<Base>>`. -/
def threeWayConstraint (base : RangeConcepts) : Bool :=
  base.randomAccess && base.threeWayComparableIter

/-- [range.chunk.fwd.iter]/20: `operator<=>(x, y)` returns
`x.current_ <=> y.current_`. -/
def threeWay (x y : ChunkIterator) : Ordering := compare x.current y.current

/-- [range.chunk.fwd.iter] synopsis: `operator-(x, y)` on two iterators
requires `sized_sentinel_for<iterator_t<Base>, iterator_t<Base>>`. -/
def diffConstraint (base : RangeConcepts) : Bool := base.sizedIter

/-- [range.chunk.fwd.iter]/23: `operator-(x, y)` returns
`(x.current_ - y.current_ + x.missing_ - y.missing_) / x.n_`
(truncating division, [expr.mul]/4). -/
def diff (x y : ChunkIterator) : Int :=
  (x.current - y.current + x.missing - y.missing).tdiv x.n

/-- [range.chunk.fwd.iter] synopsis: the `operator-` overloads with
`default_sentinel_t` require `sized_sentinel_for<sentinel_t<Base>, iterator_t<Base>>`. -/
def sentinelDiffConstraint (base : RangeConcepts) : Bool := base.sizedSentinel

/-- [range.chunk.fwd.iter]/24: `operator-(default_sentinel_t y, x)` returns
`div-ceil(x.end_ - x.current_, x.n_)`. -/
def sentinelMinus (x : ChunkIterator) : Int := divCeil (x.end_ - x.current) x.n

/-- [range.chunk.fwd.iter]/25: `operator-(x, default_sentinel_t y)`:
equivalent to `return -(y - x);`. -/
def minusSentinel (x : ChunkIterator) : Int := -(sentinelMinus x)

/-! ### Consequences -/

/-- The comparison operators of [range.chunk.fwd.iter]/16–20 are mutually
consistent: `<=>` yields `less` exactly when `<` holds, and `equal` exactly
when `==` holds. -/
theorem threeWay_consistent (x y : ChunkIterator) :
    (threeWay x y = .lt ↔ lt x y = true) ∧ (threeWay x y = .eq ↔ eq x y = true) ∧
    (threeWay x y = .gt ↔ gt x y = true) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [threeWay, lt, gt, eq, Int.compare_eq_lt, Int.compare_eq_gt]

/-- [range.chunk.fwd.iter]/16–19: `<=` and `>=` are the reflexive closures of
`<` and `>`. -/
theorem le_iff (x y : ChunkIterator) : le x y = (lt x y || eq x y) := by
  simp only [le, lt, eq]
  rcases Int.lt_trichotomy x.current y.current with h | h | h
  · have : ¬ y.current < x.current := by omega
    simp [h, this]
  · simp [h]
  · have h1 : ¬ x.current < y.current := by omega
    have h2 : ¬ x.current = y.current := by omega
    simp [h, h1, h2]

/-- The iterator that designates chunk number `k` of a base of `len`
elements with chunk size `n`: the invariant maintained by all operations of
[range.chunk.fwd.iter].  `missing_` is the number of elements by which the
last chunk falls short of `n`. -/
def AtIndex (it : ChunkIterator) (len n k : Int) : Prop :=
  it.n = n ∧ it.end_ = len ∧ 0 ≤ k ∧ it.current = min (k * n) len ∧
  it.missing = k * n - it.current ∧ it.missing < n

/-- [range.chunk.view.fwd]: `begin()` designates chunk `0`. -/
theorem begin_atIndex (v : FwdChunkView α) (hn : 0 < v.n) :
    (FwdChunkView.begin v).AtIndex (rend v.base) v.n 0 := by
  unfold AtIndex
  refine ⟨rfl, rfl, Int.le_refl _, ?_, ?_, ?_⟩ <;>
    simp only [FwdChunkView.begin, ctor, rbegin, rend] <;> omega

/-- [range.chunk.fwd.iter]/8: `++` moves from chunk `k` to chunk `k + 1`
and keeps the invariant. -/
theorem inc_atIndex {it it' : ChunkIterator} {len n k : Int} (hn : 0 < n)
    (h : it.AtIndex len n k) (hi : inc it = .ok it') : it'.AtIndex len n (k + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hpre := expects_ok hi
  rw [inc, expects, ite_eq_left_of_eq_true _ _ (eq_true hpre)] at hi
  cases hi
  have e : (k + 1) * n = k * n + n := by rw [Int.add_mul, Int.one_mul]
  simp only [AtIndex, advanceBounded, e, h1, h2]
  generalize k * n = t at *
  have hn' : 0 ≤ n := by omega
  simp only [hn', ↓reduceIte]
  refine ⟨trivial, trivial, by omega, ?_, ?_, ?_⟩ <;> omega

/-- [range.chunk.fwd.iter]/9: `--` moves from chunk `k + 1` back to chunk
`k` and keeps the invariant. -/
theorem dec_atIndex {it it' : ChunkIterator} {len n k : Int} (hn : 0 < n) (hk : 0 ≤ k)
    (h : it.AtIndex len n (k + 1)) (hlen : k * n < len) (hi : dec it = .ok it') :
    it'.AtIndex len n k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hpre := expects_ok hi
  rw [dec, expects, ite_eq_left_of_eq_true _ _ (eq_true hpre)] at hi
  cases hi
  have e : (k + 1) * n = k * n + n := by rw [Int.add_mul, Int.one_mul]
  rw [e] at h4 h5
  simp only [AtIndex, h1, h2]
  generalize k * n = t at *
  refine ⟨trivial, trivial, hk, ?_, ?_, ?_⟩ <;> omega

/-- [range.chunk.fwd.iter]/23: for iterators designating chunks `kx` and
`ky` of the same view, `x - y` is `kx - ky`. -/
theorem diff_atIndex {x y : ChunkIterator} {len n kx ky : Int} (hn : 0 < n)
    (hx : x.AtIndex len n kx) (hy : y.AtIndex len n ky) : diff x y = kx - ky := by
  obtain ⟨h1, _, _, _, h5, _⟩ := hx
  obtain ⟨_, _, _, _, g5, _⟩ := hy
  have : x.current - y.current + x.missing - y.missing = (kx - ky) * n := by
    rw [Int.sub_mul]; omega
  rw [diff, this, h1, Int.mul_tdiv_cancel _ (by omega)]

/-- [range.chunk.view.fwd]: for a common, sized base the iterator returned by
`end()` (with `missing = (n_ - distance % n_) % n_`) designates chunk number
*div-ceil*`(distance, n_)`, so that `end() - begin()` is the number of chunks. -/
theorem end_atIndex (v : FwdChunkView α) (hn : 0 < v.n) :
    (ctor v (rend v.base) ((v.n - (distance v.base).tmod v.n).tmod v.n)).AtIndex
      (rend v.base) v.n (divCeil (distance v.base) v.n) := by
  have hlen : (0 : Int) ≤ distance v.base := by unfold distance; omega
  have hd := Int.mul_tdiv_add_tmod (distance v.base) v.n
  have hr0 := Int.tmod_nonneg v.n hlen
  have hr1 := Int.tmod_lt_of_pos (distance v.base) hn
  have hq : 0 ≤ (distance v.base).tdiv v.n := Int.tdiv_nonneg hlen (by omega)
  simp only [AtIndex, ctor, rend, distance] at *
  unfold divCeil at *
  generalize (v.base.length : Int).tdiv v.n = q at *
  generalize (v.base.length : Int).tmod v.n = r at *
  generalize (v.base.length : Int) = len at *
  generalize v.n = n at *
  by_cases hr : r = 0
  · subst hr
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Int.sub_zero, Int.tmod_self] at *
    rw [Int.mul_comm q n]
    refine ⟨trivial, trivial, hq, ?_, ?_, ?_⟩ <;> omega
  · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
    have hr' : 0 < r := by omega
    have e : (q + 1) * n = n * q + n := by rw [Int.add_mul, Int.one_mul, Int.mul_comm]
    have ht : (n - r).tmod n = n - r := Int.tmod_eq_of_lt (by omega) (by omega)
    rw [e, ht]
    refine ⟨trivial, trivial, by omega, ?_, ?_, ?_⟩ <;> omega

end ChunkIterator

/-! ## Driving the iterator protocol -/

namespace FwdChunkView

/-- The range-based `for` loop over a forward `chunk_view`
([stmt.ranged]): test against `default_sentinel`, read `*it`, `++it`. -/
def collect (l : List α) : Nat → ChunkIterator → Checked (List (List α))
  | 0, _ => pure []
  | fuel + 1, it =>
    if it.eqSentinel then pure []
    else do
      let s ← it.deref
      let it' ← it.inc
      let rest ← collect l fuel it'
      pure (s.elems l :: rest)

/-- Construct the view, call `begin()`, and run the loop. -/
def traverse (base : List α) (n : Int) : Checked (List (List α)) := do
  let v ← ctor base n
  collect base (base.length + 1) (begin v)

/-- [range.chunk.overview]/2 example, executed through the iterator of
[range.chunk.fwd.iter]. -/
example : (traverse [1, 2, 3, 4, 5] 2).toOption = some [[1, 2], [3, 4], [5]] := by decide

#guard (traverse (List.range 23) 4).toOption = some (chunks 4 (List.range 23))
#guard (traverse (List.range 24) 4).toOption = some (chunks 4 (List.range 24))
#guard (traverse ([] : List Nat) 4).toOption = some []

/-- A random-access, common, sized base: used for the checks below. -/
def raConcepts : RangeConcepts :=
  { forward := true, bidirectional := true, randomAccess := true, common := true, sized := true,
    approximatelySized := true, sizedSentinel := true, sizedIter := true,
    threeWayComparableIter := true, indirectlySwappable := true }

/-- For `{1,2,3,4,5}` chunked by 2, `end()` is the iterator at the end with
`missing_ = 1`; `end() - begin() = 3`; `--end()` designates `[5]`;
`begin()[1]` is `[3, 4]`; `default_sentinel - begin() = 3`. -/
example :
    let v : FwdChunkView Nat := { base := [1, 2, 3, 4, 5], n := 2 }
    endFor raConcepts v = .iterator { current := 5, end_ := 5, n := 2, missing := 1 } ∧
    ChunkIterator.diff { current := 5, end_ := 5, n := 2, missing := 1 } (begin v) = 3 ∧
    ((ChunkIterator.dec { current := 5, end_ := 5, n := 2, missing := 1 }).bind
        (·.deref)).toOption.map (·.elems v.base) = some [5] ∧
    ((begin v).index 1).toOption.map (·.elems v.base) = some [3, 4] ∧
    (begin v).sentinelMinus = 3 ∧
    ((begin v).add 3).toOption = some { current := 5, end_ := 5, n := 2, missing := 1 } ∧
    (((begin v).add 3).bind (·.sub 2)).toOption = some { current := 2, end_ := 5, n := 2 } := by
  decide

/-- [range.chunk.fwd.iter]/10: `begin() + 4` on three chunks violates the
precondition. -/
example : (begin ({ base := [1, 2, 3, 4, 5], n := 2 } : FwdChunkView Nat)).add 4
    = .error .undefined := rfl

/-- A common but neither sized nor bidirectional base gets an end iterator
with `missing_ = 0`; a non-common base gets `default_sentinel`. -/
example :
    let v : FwdChunkView Nat := { base := [1, 2, 3, 4, 5], n := 2 }
    endFor { raConcepts with sized := false, bidirectional := false, randomAccess := false } v
      = .iterator { current := 5, end_ := 5, n := 2, missing := 0 } ∧
    endFor { raConcepts with common := false } v = .defaultSentinel ∧
    endFor { raConcepts with sized := false } v = .defaultSentinel := by
  decide

end FwdChunkView

end CppStd.Ranges.Part07
