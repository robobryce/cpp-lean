import CppStd.Ranges.Part07.Basic

/-!
# [range.chunk.overview]/1, [range.chunk.view.input], [range.chunk.outer.iter],
# [range.chunk.outer.value], [range.chunk.inner.iter]
-/

namespace CppStd.Ranges.Part07

/-! ## [range.chunk.overview]/1: what a chunk view denotes -/

/-- Auxiliary for `chunks` with explicit fuel (the number of chunks never
exceeds the number of elements). -/
def chunksFuel (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take n :: chunksFuel n fuel (l.drop n)

/-- [range.chunk.overview]/1: the range of `N`-sized non-overlapping
successive chunks of the elements of the original view, in order; the last
chunk can have fewer than `N` elements. -/
def chunks (n : Nat) (l : List α) : List (List α) := chunksFuel n l.length l

/-- [range.chunk.overview]/2 example: `{1,2,3,4,5} | views::chunk(2)` is
`[1, 2] [3, 4] [5]`. -/
example : chunks 2 [1, 2, 3, 4, 5] = [[1, 2], [3, 4], [5]] := by decide

/-- [range.chunk.overview]/1: with enough fuel the chunks concatenate to the original range. -/
theorem chunksFuel_flatten {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → (chunksFuel n fuel l).flatten = l := by
  intro fuel
  induction fuel with
  | zero => intro l h; cases l <;> simp_all [chunksFuel]
  | succ f ih =>
    intro l h
    cases l with
    | nil => simp [chunksFuel]
    | cons a t =>
      have hd : ((a :: t).drop n).length ≤ f := by
        simp only [List.length_drop, List.length_cons] at *; omega
      simp [chunksFuel, ih _ hd]

/-- [range.chunk.overview]/1: the chunks are successive and non-overlapping:
concatenated in order they give back the original elements. -/
theorem chunks_flatten {n : Nat} (hn : 0 < n) (l : List α) : (chunks n l).flatten = l :=
  chunksFuel_flatten hn _ l (Nat.le_refl _)

/-- [range.chunk.overview]/1: every chunk has at most `N` elements (fuel-indexed form). -/
theorem chunksFuel_length_le (n : Nat) :
    ∀ (fuel : Nat) (l : List α), ∀ c ∈ chunksFuel n fuel l, c.length ≤ n ∧ c ≠ [] ∨ n = 0 := by
  intro fuel
  induction fuel with
  | zero => intro l c h; simp [chunksFuel] at h
  | succ f ih =>
    intro l c h
    cases l with
    | nil => simp [chunksFuel] at h
    | cons a t =>
      simp only [chunksFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons] at h
      rcases h with h | h
      · subst h
        cases n with
        | zero => exact .inr rfl
        | succ m => left; simp [List.length_take]; omega
      · exact ih _ c h

/-- [range.chunk.overview]/1: every chunk is non-empty and has at most `N`
elements. -/
theorem chunks_length_le {n : Nat} (hn : 0 < n) (l : List α) :
    ∀ c ∈ chunks n l, c.length ≤ n ∧ c ≠ [] := by
  intro c h
  rcases chunksFuel_length_le n _ l c h with h | h
  · exact h
  · omega

/-- [range.chunk.overview]/1: the number of chunks is the ceiling of `size / N` (fuel-indexed form). -/
theorem chunksFuel_count {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel →
      ((chunksFuel n fuel l).length : Int) = divCeil l.length n := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h
    have : l = [] := by cases l <;> simp_all
    subst this; simp [chunksFuel, divCeil_zero]
  | succ f ih =>
    intro l h
    cases l with
    | nil => simp [chunksFuel, divCeil_zero]
    | cons a t =>
      have hd : ((a :: t).drop n).length ≤ f := by
        simp only [List.length_drop, List.length_cons] at *; omega
      have hrec := ih _ hd
      simp only [chunksFuel, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [Int.natCast_add, hrec, List.length_drop]
      simp only [List.length_cons]
      by_cases hle : t.length + 1 ≤ n
      · have h0 : t.length + 1 - n = 0 := by omega
        rw [h0, show ((0 : Nat) : Int) = 0 from rfl, divCeil_zero,
          divCeil_small (by omega) (by omega)]; rfl
      · have h1 : ((t.length + 1 - n : Nat) : Int) = ((t.length + 1 : Nat) : Int) - (n : Int) := by
          omega
        rw [h1]
        exact divCeil_sub (by omega) (by omega)

/-- The number of chunks is *div-ceil* of the number of elements by `N`,
which is what `chunk_view::size` returns ([range.chunk.view.input]/5). -/
theorem chunks_count {n : Nat} (hn : 0 < n) (l : List α) :
    ((chunks n l).length : Int) = divCeil l.length n :=
  chunksFuel_count hn _ l (Nat.le_refl _)

/-! ## [range.chunk.view.input] -/

/-- [range.chunk.view.input] synopsis: the exposition-only data members of
`chunk_view<V>` for an input range `V`: `base_`, `n_`, `remainder_ = 0`, and
the *non-propagating-cache* `current_` (initially empty). -/
structure ChunkView (α : Type) where
  base : List α
  n : Int
  remainder : Int := 0
  current : Option Int := none
  deriving Repr, DecidableEq

/-- [range.chunk.outer.iter] synopsis: *outer-iterator* stores only
`parent_`, a pointer to the `chunk_view`.  Its operations below take the
state of `*parent_` explicitly. -/
structure OuterIterator where
  parent : Addr
  deriving Repr, DecidableEq

/-- [range.chunk.inner.iter] synopsis: *inner-iterator* stores only
`parent_`. -/
structure InnerIterator where
  parent : Addr
  deriving Repr, DecidableEq

/-- [range.chunk.outer.value] synopsis: `outer-iterator::value_type` stores
only `parent_`. -/
structure OuterValue where
  parent : Addr
  deriving Repr, DecidableEq

namespace ChunkView

/-- [range.chunk.view.input] synopsis: the class template requires
`view<V>` and `input_range<V>`. -/
def classConstraint (V : ViewType) : Bool := V.self.input

/-- [range.chunk.view.input]/1–2: `chunk_view(V base, range_difference_t<V> n)`.
*Preconditions:* `n > 0`.  *Effects:* initializes `base_` with
`std::move(base)` and `n_` with `n` (the other members keep their default
member initializers). -/
def ctor (base : List α) (n : Int) : Checked (ChunkView α) :=
  expects (n > 0) (.ok { base := base, n := n })

/-- [range.chunk.view.input] synopsis: `base() const &` requires
`copy_constructible<V>`; `base() &&` is unconstrained. -/
def baseConstraint (V : ViewType) (rvalueThis : Bool) : Bool :=
  rvalueThis || V.copyConstructible

/-- [range.chunk.view.input] synopsis: both `base()` overloads return (a copy
of, or the moved) `base_`. -/
def getBase (v : ChunkView α) : List α := v.base

/-- [range.chunk.outer.iter]/1: the exposition-only constructor of
*outer-iterator* initializes `parent_` with `addressof(parent)`. -/
def OuterIterator.ctor (parent : Addr) : OuterIterator := ⟨parent⟩

/-- [range.chunk.view.input]/3: `begin()`.  Equivalent to
`current_ = ranges::begin(base_); remainder_ = n_; return outer-iterator(*this);`.
`self` is the address of the view; the result is the new state of the view
and the iterator. -/
def begin (self : Addr) (v : ChunkView α) : ChunkView α × OuterIterator :=
  ({ v with current := some (rbegin v.base), remainder := v.n }, OuterIterator.ctor self)

/-- [range.chunk.view.input]/4: `end() const noexcept` returns
`default_sentinel`. -/
def end_ (_ : ChunkView α) : EndResult OuterIterator Empty := .defaultSentinel

/-- [range.chunk.view.input] synopsis: `size()` requires `sized_range<V>`,
`size() const` requires `sized_range<const V>`. -/
def sizeConstraint (V : ViewType) (Const : Bool) : Bool := V.models Const (·.sized)

/-- [range.chunk.view.input]/5: `size()`: equivalent to
`return to-unsigned-like(div-ceil(ranges::distance(base_), n_));`.  `w` is
the width of the unsigned-integer-like result type. -/
def size (w : Nat) (v : ChunkView α) : Nat :=
  toUnsignedLike w (divCeil (distance v.base) v.n)

/-- [range.chunk.view.input] synopsis: `reserve_hint()` requires
`approximately_sized_range<V>` (resp. of `const V`). -/
def reserveHintConstraint (V : ViewType) (Const : Bool) : Bool :=
  V.models Const (·.approximatelySized)

/-- [range.chunk.view.input]/6: `reserve_hint()`: equivalent to
`auto s = static_cast<range_difference_t<…>>(ranges::reserve_hint(base_));
return to-unsigned-like(div-ceil(s, n_));`.  `hint` is the value of
`ranges::reserve_hint(base_)` ([range.prim.size.hint]) after the cast. -/
def reserveHint (w : Nat) (hint : Int) (v : ChunkView α) : Nat :=
  toUnsignedLike w (divCeil hint v.n)

/-- `*current_`: reading the *non-propagating-cache* ([range.nonprop.cache])
has the precondition that it holds a value. -/
def cur (p : ChunkView α) : Checked Int :=
  match p.current with
  | some c => .ok c
  | none => .error .undefined

/-- [range.chunk.view.input]/5 agrees with [range.chunk.overview]/1: for a
valid view, `size()` is the number of chunks (when representable). -/
theorem size_eq_chunks (w : Nat) (v : ChunkView α) (hn : 0 < v.n)
    (hw : ((chunks v.n.toNat v.base).length : Int) < 2 ^ w) :
    size w v = (chunks v.n.toNat v.base).length := by
  have hc := chunks_count (n := v.n.toNat) (by omega) v.base
  have hnn : ((v.n.toNat : Nat) : Int) = v.n := by omega
  rw [hnn] at hc
  have := toUnsignedLike_of_nonneg (w := w) (x := divCeil (distance v.base) v.n)
    (by unfold distance; rw [← hc]; omega) (by unfold distance; rw [← hc]; exact hw)
  unfold size
  unfold distance at *
  omega

end ChunkView

/-! ## [range.chunk.outer.iter] -/

namespace OuterIterator
open ChunkView

/-- [range.chunk.outer.iter] synopsis: `iterator_concept` is
`input_iterator_tag`. -/
def iteratorConcept : IterTag := .input

/-- [range.chunk.outer.iter]/7: `operator==(x, default_sentinel)`: equivalent to
`return *x.parent_->current_ == ranges::end(x.parent_->base_) && x.parent_->remainder_ != 0;`.
`p` is the state of `*x.parent_`. -/
def eqSentinel (p : ChunkView α) : Checked Bool := do
  let c ← cur p
  pure (c == rend p.base && p.remainder != 0)

/-- [range.chunk.outer.value]/1: the exposition-only constructor of
`value_type` initializes `parent_` with `addressof(parent)`. -/
def _root_.CppStd.Ranges.Part07.OuterValue.ctor (parent : Addr) : OuterValue := ⟨parent⟩

/-- [range.chunk.outer.iter]/2–3: `operator*() const`.  *Preconditions:*
`*this == default_sentinel` is `false`.  *Returns:* `value_type(*parent_)`. -/
def deref (it : OuterIterator) (p : ChunkView α) : Checked OuterValue := do
  let e ← eqSentinel p
  expects (e = false) (pure (OuterValue.ctor it.parent))

/-- [range.chunk.outer.iter]/4–5: `operator++()`.  *Preconditions:*
`*this == default_sentinel` is `false`.  *Effects:* equivalent to
`ranges::advance(*parent_->current_, parent_->remainder_, ranges::end(parent_->base_));
parent_->remainder_ = parent_->n_; return *this;`.  Returns the new state of
`*parent_`. -/
def inc (p : ChunkView α) : Checked (ChunkView α) := do
  let e ← eqSentinel p
  let c ← cur p
  expects (e = false)
    (pure { p with current := some (advanceBounded c p.remainder (rend p.base)).1,
                   remainder := p.n })

/-- [range.chunk.outer.iter]/6: `operator++(int)` (returning `void`):
equivalent to `++*this`. -/
def postInc (p : ChunkView α) : Checked (ChunkView α) := inc p

/-- [range.chunk.outer.iter] synopsis: both `operator-` overloads require
`sized_sentinel_for<sentinel_t<V>, iterator_t<V>>`. -/
def minusConstraint (V : ViewType) : Bool := V.self.sizedSentinel

/-- [range.chunk.outer.iter]/8: `operator-(default_sentinel_t y, const outer-iterator& x)`:
```
const auto dist = ranges::end(x.parent_->base_) - *x.parent_->current_;
if (dist < x.parent_->remainder_) { return dist == 0 ? 0 : 1; }
return div-ceil(dist - x.parent_->remainder_, x.parent_->n_) + 1;
``` -/
def sentinelMinus (p : ChunkView α) : Checked Int := do
  let c ← cur p
  let dist := rend p.base - c
  pure (if dist < p.remainder then (if dist = 0 then 0 else 1)
        else divCeil (dist - p.remainder) p.n + 1)

/-- [range.chunk.outer.iter]/9: `operator-(const outer-iterator& x, default_sentinel_t y)`:
equivalent to `return -(y - x);`. -/
def minusSentinel (p : ChunkView α) : Checked Int := do
  let d ← sentinelMinus p
  pure (-d)

/-- Immediately after `begin()` the iterator equals `default_sentinel`
exactly when the underlying range is empty ([range.chunk.view.input]/3 with
[range.chunk.outer.iter]/7). -/
theorem eqSentinel_begin (self : Addr) (v : ChunkView α) (hn : 0 < v.n) :
    eqSentinel (begin self v).1 = .ok (v.base.isEmpty) := by
  have h : (v.n != 0) = true := by simp; omega
  cases hb : v.base with
  | nil => simp [eqSentinel, begin, cur, rbegin, rend, bind, Except.bind, pure, Except.pure, h, hb]
  | cons a t =>
    simp [eqSentinel, begin, cur, rbegin, rend, bind, Except.bind, pure, Except.pure, hb]
    omega

/-- Immediately after `begin()`, `default_sentinel - it` is the number of
chunks, i.e. the value `size()` converts ([range.chunk.outer.iter]/8 agrees
with [range.chunk.view.input]/5). -/
theorem sentinelMinus_begin (self : Addr) (v : ChunkView α) (hn : 0 < v.n) :
    sentinelMinus (begin self v).1 = .ok (divCeil (distance v.base) v.n) := by
  simp only [sentinelMinus, begin, cur, rbegin, rend, distance, bind, Except.bind, pure,
    Except.pure, Int.sub_zero]
  congr 1
  split
  · next h =>
    split
    · next h0 => rw [h0, divCeil_zero]
    · next h0 => rw [divCeil_small (by omega) (by omega)]
  · next h => exact divCeil_sub (by omega) hn

end OuterIterator

/-! ## [range.chunk.outer.value] -/

namespace InnerIterator

/-- [range.chunk.inner.iter]/1: the exposition-only constructor (which is
`noexcept`) initializes `parent_` with `addressof(parent)`. -/
def ctor (parent : Addr) : InnerIterator := ⟨parent⟩

end InnerIterator

namespace OuterValue
open ChunkView

/-- [range.chunk.outer.value]/2: `begin() const noexcept` returns
`inner-iterator(*parent_)`. -/
def begin (x : OuterValue) : InnerIterator := InnerIterator.ctor x.parent

/-- [range.chunk.outer.value]/3: `end() const noexcept` returns
`default_sentinel`. -/
def end_ (_ : OuterValue) : EndResult InnerIterator Empty := .defaultSentinel

/-- [range.chunk.outer.value] synopsis: `size()` requires
`sized_sentinel_for<sentinel_t<V>, iterator_t<V>>`. -/
def sizeConstraint (V : ViewType) : Bool := V.self.sizedSentinel

/-- [range.chunk.outer.value]/4: `size() const`: equivalent to
`return to-unsigned-like(ranges::min(parent_->remainder_,
ranges::end(parent_->base_) - *parent_->current_));`. -/
def size (w : Nat) (p : ChunkView α) : Checked Nat := do
  let c ← cur p
  pure (toUnsignedLike w (min p.remainder (rend p.base - c)))

/-- [range.chunk.outer.value]/5: `reserve_hint() const noexcept`: equivalent to
`return to-unsigned-like(parent_->remainder_);`. -/
def reserveHint (w : Nat) (p : ChunkView α) : Nat := toUnsignedLike w p.remainder

end OuterValue

/-! ## [range.chunk.inner.iter] -/

namespace InnerIterator
open ChunkView

/-- [range.chunk.inner.iter] synopsis: `iterator_concept` is
`input_iterator_tag`. -/
def iteratorConcept : IterTag := .input

/-- [range.chunk.inner.iter]/2: `base() const &`: equivalent to
`return *parent_->current_;`. -/
def base (p : ChunkView α) : Checked Int := cur p

/-- [range.chunk.inner.iter]/8: `operator==(x, default_sentinel)` returns
`x.parent_->remainder_ == 0`. -/
def eqSentinel (p : ChunkView α) : Bool := p.remainder == 0

/-- `**parent_->current_`: dereferencing the underlying iterator requires it
to be dereferenceable ([iterator.cpp17.general]). -/
def derefCurrent (p : ChunkView α) : Checked α := do
  let c ← cur p
  match elemAt p.base c with
  | some a => pure a
  | none => .error .undefined

/-- [range.chunk.inner.iter]/3–4: `operator*() const`.  *Preconditions:*
`*this == default_sentinel` is `false`.  *Effects:* equivalent to
`return **parent_->current_;`. -/
def deref (p : ChunkView α) : Checked α :=
  expects (eqSentinel p = false) (derefCurrent p)

/-- [range.chunk.inner.iter]/5–6: `operator++()`.  *Preconditions:*
`*this == default_sentinel` is `false`.  *Effects:* equivalent to
```
++*parent_->current_;
if (*parent_->current_ == ranges::end(parent_->base_)) parent_->remainder_ = 0;
else --parent_->remainder_;
return *this;
``` -/
def inc (p : ChunkView α) : Checked (ChunkView α) :=
  expects (eqSentinel p = false) do
    let c ← cur p
    let c' := c + 1
    pure { p with current := some c',
                  remainder := if c' = rend p.base then 0 else p.remainder - 1 }

/-- [range.chunk.inner.iter]/7: `operator++(int)` (returning `void`):
equivalent to `++*this`. -/
def postInc (p : ChunkView α) : Checked (ChunkView α) := inc p

/-- [range.chunk.inner.iter] synopsis: both `operator-` overloads require
`sized_sentinel_for<sentinel_t<V>, iterator_t<V>>`. -/
def minusConstraint (V : ViewType) : Bool := V.self.sizedSentinel

/-- [range.chunk.inner.iter]/9: `operator-(default_sentinel_t y, const inner-iterator& x)`:
equivalent to `return ranges::min(x.parent_->remainder_,
ranges::end(x.parent_->base_) - *x.parent_->current_);`. -/
def sentinelMinus (p : ChunkView α) : Checked Int := do
  let c ← cur p
  pure (min p.remainder (rend p.base - c))

/-- [range.chunk.inner.iter]/10: `operator-(const inner-iterator& x, default_sentinel_t y)`:
equivalent to `return -(y - x);`. -/
def minusSentinel (p : ChunkView α) : Checked Int := do
  let d ← sentinelMinus p
  pure (-d)

/-- [range.chunk.inner.iter]/11: `iter_move(i)`: equivalent to
`return ranges::iter_move(*i.parent_->current_);`.  `mv` is the effect of
`ranges::iter_move` of the underlying iterator on the denoted element
([iterator.cust.move]). -/
def iterMove (mv : α → β) (p : ChunkView α) : Checked β := do
  let a ← derefCurrent p
  pure (mv a)

/-- [range.chunk.inner.iter] synopsis: `iter_move` is
`noexcept(noexcept(ranges::iter_move(*i.parent_->current_)))`: whether a call
can exit via an exception, given whether the underlying `iter_move` can. -/
def iterMoveCanThrow (underlyingNoexcept : Bool) : Bool := !underlyingNoexcept

/-- [range.chunk.inner.iter] synopsis: `iter_swap` requires
`indirectly_swappable<iterator_t<V>>`. -/
def iterSwapConstraint (V : ViewType) : Bool := V.self.indirectlySwappable

/-- [range.chunk.inner.iter]/12: `iter_swap(x, y)`: equivalent to
`ranges::iter_swap(*x.parent_->current_, *y.parent_->current_);`
([iterator.cust.swap]: exchanges the values denoted by the two underlying
iterators).  `px`, `py` are the states of `*x.parent_` and `*y.parent_`;
the element sequences are updated in place. -/
def iterSwap (px py : ChunkView α) : Checked (ChunkView α × ChunkView α) := do
  let cx ← cur px
  let cy ← cur py
  let a ← derefCurrent px
  let b ← derefCurrent py
  pure ({ px with base := px.base.set cx.toNat b }, { py with base := py.base.set cy.toNat a })

/-- [range.chunk.inner.iter] synopsis: `iter_swap` is
`noexcept(noexcept(ranges::iter_swap(*x.parent_->current_, *y.parent_->current_)))`. -/
def iterSwapCanThrow (underlyingNoexcept : Bool) : Bool := !underlyingNoexcept

/-- After `++` on an inner iterator the `default_sentinel - it` distance
drops by exactly one ([range.chunk.inner.iter]/6, /9). -/
theorem sentinelMinus_inc {p p' : ChunkView α} {c : Int} (hc : p.current = some c)
    (hr : 0 < p.remainder) (h : inc p = .ok p') :
    sentinelMinus p' = (fun d => d - 1) <$> sentinelMinus p := by
  have he : eqSentinel p = false := by simp [eqSentinel]; omega
  simp only [inc, expects, he, ↓reduceIte, cur, hc, bind, Except.bind, pure, Except.pure] at h
  cases h
  simp only [sentinelMinus, cur, hc, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map]
  congr 1
  split <;> omega

end InnerIterator

/-! ## Driving the iterator protocol ([range.chunk.overview]/2 example) -/

namespace ChunkView

/-- The loop `for (auto i : r)` over one `value_type` `r`
([stmt.ranged]): repeatedly test `it == default_sentinel`, read `*it`, and
`++it`.  `fuel` bounds the number of iterations. -/
def collectInner : Nat → ChunkView α → Checked (List α × ChunkView α)
  | 0, p => pure ([], p)
  | fuel + 1, p =>
    if InnerIterator.eqSentinel p then pure ([], p)
    else do
      let x ← InnerIterator.deref p
      let p' ← InnerIterator.inc p
      let (xs, p'') ← collectInner fuel p'
      pure (x :: xs, p'')

/-- The outer loop `for (auto r : chunk_view)`: for every outer position,
traverse the inner range completely and then `++` the outer iterator. -/
def collectOuter : Nat → ChunkView α → Checked (List (List α))
  | 0, _ => pure []
  | fuel + 1, p => do
    if (← OuterIterator.eqSentinel p) then pure []
    else
      let (xs, p') ← collectInner (p.base.length + 1) p
      let p'' ← OuterIterator.inc p'
      let rest ← collectOuter fuel p''
      pure (xs :: rest)

/-- Construct `chunk_view(base, n)`, call `begin()`, and run the nested
range-based `for` loops of the example in [range.chunk.overview]/2. -/
def traverse (base : List α) (n : Int) : Checked (List (List α)) := do
  let v ← ctor base n
  collectOuter (base.length + 1) (begin 0 v).1

/-- [range.chunk.overview]/2 example, executed through the iterator
protocol of [range.chunk.outer.iter] and [range.chunk.inner.iter]. -/
example : (traverse [1, 2, 3, 4, 5] 2).toOption = some [[1, 2], [3, 4], [5]] := by decide

#guard (traverse [1, 2, 3, 4, 5, 6] 3).toOption = some (chunks 3 [1, 2, 3, 4, 5, 6])
#guard (traverse [1, 2, 3, 4, 5, 6, 7] 10).toOption = some (chunks 10 [1, 2, 3, 4, 5, 6, 7])
#guard (traverse ([] : List Nat) 4).toOption = some []
#guard (traverse (List.range 23) 4).toOption = some (chunks 4 (List.range 23))
/-- [range.chunk.view.input]/1: violating `n > 0` is undefined behavior. -/
example : traverse [1, 2, 3] 0 = .error .undefined := rfl

/-- A skipped inner range: `++` on the outer iterator advances over the rest
of the current chunk ([range.chunk.outer.iter]/5). -/
example :
    ((ctor [1, 2, 3, 4, 5] 2).bind fun v =>
      (OuterIterator.inc (begin 0 v).1).bind fun p => InnerIterator.deref p).toOption
      = some 3 := by decide

#guard (((ctor [1, 2, 3, 4, 5] 2).map fun v => size 64 v).toOption) = some 3
#guard (((ctor [1, 2, 3, 4, 5] 2).bind fun v =>
  OuterIterator.minusSentinel (begin 0 v).1).toOption) = some (-3)

end ChunkView

end CppStd.Ranges.Part07
