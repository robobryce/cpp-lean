import CppStd.Ranges.Part07.Basic

/-!
# [range.chunk.by]: [range.chunk.by.overview], [range.chunk.by.view],
[range.chunk.by.iter]
-/

namespace CppStd.Ranges.Part07

/-! ## [range.chunk.by.overview] -/

/-- [range.chunk.by.overview]/1: `chunk_by_view` takes a view and a
predicate, and splits the view into subranges between each pair of adjacent
elements for which the predicate returns `false`. -/
def chunkBy (pred : α → α → Bool) : List α → List (List α)
  | [] => []
  | a :: t =>
    match chunkBy pred t with
    | (b :: c) :: rest => if pred a b then (a :: b :: c) :: rest else [a] :: (b :: c) :: rest
    | [] :: rest => [a] :: rest
    | [] => [[a]]

/-- [range.chunk.by.overview]/2 example:
`{1, 2, 2, 3, 0, 4, 5, 2} | views::chunk_by(ranges::less_equal{})` prints
`[1, 2, 2, 3] [0, 4, 5] [2]`. -/
example : chunkBy (· ≤ ·) [1, 2, 2, 3, 0, 4, 5, 2] = [[1, 2, 2, 3], [0, 4, 5], [2]] := by
  decide

/-- [range.chunk.by.overview]/1: the subranges are consecutive pieces of
the view: concatenating them gives the view back. -/
theorem chunkBy_flatten (pred : α → α → Bool) (l : List α) : (chunkBy pred l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold chunkBy
    split
    · rename_i b c rest h
      rw [h] at ih
      split <;> simpa using ih
    · rename_i rest h
      rw [h] at ih
      simpa using ih
    · rename_i h
      rw [h] at ih
      simpa using ih

/-- [range.chunk.by.overview]/1: no subrange is empty. -/
theorem chunkBy_ne_nil (pred : α → α → Bool) (l : List α) : [] ∉ chunkBy pred l := by
  induction l with
  | nil => simp [chunkBy]
  | cons a t ih =>
    unfold chunkBy
    split
    · rename_i b c rest h
      rw [h] at ih
      split <;> simp_all
    · rename_i rest h
      rw [h] at ih
      simp at ih
    · simp

#guard [[], [1], [1, 1], [3, 2, 1], [1, 2, 1, 2, 2, 0], [5, 5, 4, 6, 7, 1, 1]].all fun l =>
  chunkBy (· ≤ ·) l = l.splitBy (· ≤ ·) && chunkBy (· == ·) l = l.splitBy (· == ·)

/-! ## [alg.adjacent.find] on positions -/

/-- [range.chunk.by.view]: the value of `invoke(pred, *i, *(i+1))` for the
adjacent positions `k`, `k + 1` of the base; `true` when either position is
not dereferenceable (the predicate is then never invoked). -/
def adjPred (pred : α → α → Bool) (l : List α) (k : Nat) : Bool :=
  match l[k]?, l[k + 1]? with
  | some a, some b => pred a b
  | _, _ => true

/-- [alg.adjacent.find]: `ranges::adjacent_find(first, last, q)` returns the
first iterator `i` such that both `i` and `i + 1` are in `[first, last)`
and `q(*i, *(i + 1))` holds, and `last` if there is none.  `q k` is the
value of the predicate at positions `k`, `k + 1`; `fuel` bounds the scan and
is `last - first` at top level. -/
def adjacentFindFuel (q : Nat → Bool) (last : Nat) : Nat → Nat → Nat
  | 0, _ => last
  | fuel + 1, i =>
    if i + 1 < last then (if q i then i else adjacentFindFuel q last fuel (i + 1)) else last

/-- [alg.adjacent.find]: `ranges::adjacent_find(first, last, q)`. -/
def adjacentFind (q : Nat → Bool) (first last : Nat) : Nat :=
  adjacentFindFuel q last (last - first) first

/-- [alg.adjacent.find]: the result is `last` when no adjacent pair in the
range satisfies `q`. -/
theorem adjacentFindFuel_eq_last {q : Nat → Bool} {last : Nat} :
    ∀ (fuel i : Nat), (∀ k, i ≤ k → k + 1 < last → q k = false) →
      adjacentFindFuel q last fuel i = last := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ f ih =>
    intro i h
    unfold adjacentFindFuel
    split
    · rename_i hi
      rw [h i (Nat.le_refl _) hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) fun k hk => h k (by omega)
    · rfl

/-- [alg.adjacent.find]: conversely, if the result is `last` then no
adjacent pair in the range satisfies `q`. -/
theorem adjacentFindFuel_last_imp {q : Nat → Bool} {last : Nat} :
    ∀ (fuel i : Nat), last - i ≤ fuel → adjacentFindFuel q last fuel i = last →
      ∀ k, i ≤ k → k + 1 < last → q k = false := by
  intro fuel
  induction fuel with
  | zero => intro i hf _ k hk hk'; omega
  | succ f ih =>
    intro i hf h k hk hk'
    unfold adjacentFindFuel at h
    have hi : i + 1 < last := by omega
    simp only [hi, ↓reduceIte] at h
    cases hq : q i with
    | true => simp only [hq, ↓reduceIte] at h; omega
    | false =>
      simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hik : k = i
      · subst hik; exact hq
      · exact ih (i + 1) (by omega) h k (by omega) hk'

/-- [alg.adjacent.find]: characterization of "`adjacent_find` returns
`last`". -/
theorem adjacentFind_eq_last_iff {q : Nat → Bool} {first last : Nat} :
    adjacentFind q first last = last ↔ ∀ k, first ≤ k → k + 1 < last → q k = false :=
  ⟨adjacentFindFuel_last_imp _ _ (Nat.le_refl _), adjacentFindFuel_eq_last _ _⟩

/-! ## [range.chunk.by.view] -/

/-- [range.chunk.by.iter] synopsis: the exposition-only data members of
`chunk_by_view<V, Pred>::iterator`: `parent_ = nullptr` (`none`),
`current_`, `next_` (value-initialized). -/
structure ChunkByIterator where
  parent : Option Addr := none
  current : Int := 0
  next : Int := 0
  deriving Repr, DecidableEq

/-- [range.chunk.by.view] synopsis: the exposition-only data members:
`base_`, and `pred_` of type *movable-box*`<Pred>` ([range.move.wrap]),
which may hold no value (`none`); together with the cache that
[range.chunk.by.view]/5 requires for `begin()`. -/
structure ChunkByView (α : Type) where
  base : List α
  pred : Option (α → α → Bool)
  cachedBegin : Option ChunkByIterator := none

/-- [range.chunk.by.view] synopsis: the properties of `V` and `Pred` that
the class template and its members constrain on. -/
structure ChunkByTypes where
  /-- The view type `V`. -/
  V : ViewType
  /-- `indirect_binary_predicate<Pred, iterator_t<V>, iterator_t<V>>`. -/
  indirectBinaryPredicate : Bool
  /-- `is_object_v<Pred>`. -/
  predIsObject : Bool
  /-- `default_initializable<V>`. -/
  viewDefaultInitializable : Bool
  /-- `default_initializable<Pred>`. -/
  predDefaultInitializable : Bool
  deriving Repr, DecidableEq

namespace ChunkByIterator

/-- [range.chunk.by.iter]/2: `iterator(chunk_by_view& parent, current, next)`
initializes `parent_` with `addressof(parent)`, `current_` with `current`,
and `next_` with `next`. -/
def ctor (parent : Addr) (current next : Int) : ChunkByIterator :=
  { parent := some parent, current := current, next := next }

end ChunkByIterator

namespace ChunkByView

/-- [range.chunk.by.view] synopsis: `chunk_by_view<V, Pred>` requires
`forward_range<V>`, `indirect_binary_predicate<Pred, iterator_t<V>, iterator_t<V>>`,
`view<V>` and `is_object_v<Pred>`. -/
def classConstraint (T : ChunkByTypes) : Bool :=
  T.V.self.forward && T.indirectBinaryPredicate && T.predIsObject

/-- [range.chunk.by.view] synopsis: the defaulted default constructor
requires `default_initializable<V> && default_initializable<Pred>`. -/
def defaultCtorConstraint (T : ChunkByTypes) : Bool :=
  T.viewDefaultInitializable && T.predDefaultInitializable

/-- [range.chunk.by.view] synopsis: `chunk_by_view() = default`: `base_` is
`V()` and `pred_` is default-initialized; `defaultPred` is the
value-initialized `Pred`. -/
def defaultCtor (defaultBase : List α) (defaultPred : α → α → Bool) : ChunkByView α :=
  { base := defaultBase, pred := some defaultPred }

/-- [range.chunk.by.view]/1: `chunk_by_view(V base, Pred pred)` initializes
`base_` with `std::move(base)` and `pred_` with `std::move(pred)`. -/
def ctor (base : List α) (pred : α → α → Bool) : ChunkByView α :=
  { base := base, pred := some pred }

/-- [range.chunk.by.view] synopsis: `base() const &` requires
`copy_constructible<V>`; `base() &&` is unconstrained. -/
def baseConstraint (T : ChunkByTypes) (rvalueThis : Bool) : Bool :=
  rvalueThis || T.V.copyConstructible

/-- [range.chunk.by.view] synopsis: `base()` returns `base_`. -/
def getBase (v : ChunkByView α) : List α := v.base

/-- [range.chunk.by.view]/2: `pred() const`: equivalent to `return *pred_;`.
Dereferencing a *movable-box* that holds no value violates the precondition
of `optional::operator*` ([optional.observe]). -/
def getPred (v : ChunkByView α) : Checked (α → α → Bool) :=
  match v.pred with
  | some p => pure p
  | none => .error .undefined

/-- [range.chunk.by.view]/7–8: *find-next*`(current)`.  *Preconditions:*
`pred_.has_value()`.  *Returns:*
`ranges::next(ranges::adjacent_find(current, ranges::end(base_), not_fn(ref(*pred_))), 1, ranges::end(base_))`. -/
def findNext (v : ChunkByView α) (current : Int) : Checked Int :=
  match v.pred with
  | none => .error .undefined
  | some p =>
    pure (nextBounded
      (adjacentFind (fun k => !adjPred p v.base k) current.toNat v.base.length) 1 (rend v.base))

/-- [range.chunk.by.view]/10: the specification of the result `i` of
*find-prev*`(current)`: `i` is in `[ranges::begin(base_), current)`;
`ranges::adjacent_find(i, current, not_fn(ref(*pred_)))` is equal to
`current`; and if `i` is not `ranges::begin(base_)`, then
`bool(invoke(*pred_, *ranges::prev(i), *i))` is `false`. -/
def FindPrevSpec (p : α → α → Bool) (l : List α) (current i : Nat) : Prop :=
  i < current ∧ adjacentFind (fun k => !adjPred p l k) i current = current ∧
  (i ≠ 0 → adjPred p l (i - 1) = false)

/-- [range.chunk.by.view]/10: an algorithm computing the iterator specified
there: scan backwards from `m` while the predicate holds on the pair before. -/
def findPrevScan (p : α → α → Bool) (l : List α) : Nat → Nat
  | 0 => 0
  | m + 1 => if adjPred p l m then findPrevScan p l m else m + 1

/-- [range.chunk.by.view] synopsis: *find-prev* requires
`bidirectional_range<V>`. -/
def findPrevConstraint (T : ChunkByTypes) : Bool := T.V.self.bidirectional

/-- [range.chunk.by.view]/9–10: *find-prev*`(current)`.  *Preconditions:*
`current` is not equal to `ranges::begin(base_)`, and `pred_.has_value()`.
*Returns:* the iterator specified by `FindPrevSpec`. -/
def findPrev (v : ChunkByView α) (current : Int) : Checked Int :=
  match v.pred with
  | none => .error .undefined
  | some p =>
    expects (current ≠ rbegin v.base ∧ 0 ≤ current ∧ current ≤ rend v.base)
      (pure (findPrevScan p v.base (current.toNat - 1) : Nat))

/-- [range.chunk.by.view]/10: the backwards scan from `m` ends at or before `m`. -/
theorem findPrevScan_le (p : α → α → Bool) (l : List α) (m : Nat) : findPrevScan p l m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => unfold findPrevScan; split <;> omega

/-- [range.chunk.by.view]/10: the predicate holds on every adjacent pair the backwards scan passed over. -/
theorem findPrevScan_run (p : α → α → Bool) (l : List α) (m : Nat) :
    ∀ k, findPrevScan p l m ≤ k → k < m → adjPred p l k = true := by
  induction m with
  | zero => intro k _ h; omega
  | succ m ih =>
    intro k hk hk'
    unfold findPrevScan at hk
    split at hk
    · rename_i hm
      by_cases hkm : k = m
      · subst hkm; exact hm
      · exact ih k hk (by omega)
    · omega

/-- [range.chunk.by.view]/10: unless the backwards scan reached `begin`, the predicate is `false` on the pair just before its result. -/
theorem findPrevScan_boundary (p : α → α → Bool) (l : List α) (m : Nat)
    (h : findPrevScan p l m ≠ 0) : adjPred p l (findPrevScan p l m - 1) = false := by
  induction m with
  | zero => exact absurd rfl h
  | succ m ih =>
    unfold findPrevScan at h ⊢
    split
    · rename_i hm; simp only [hm, ↓reduceIte] at h; exact ih h
    · rename_i hm; simpa using hm

/-- [range.chunk.by.view]/10: the backwards scan returns an iterator
satisfying the specification. -/
theorem findPrevScan_spec (p : α → α → Bool) (l : List α) (current : Nat) (h : 0 < current) :
    FindPrevSpec p l current (findPrevScan p l (current - 1)) := by
  have hle := findPrevScan_le p l (current - 1)
  refine ⟨by omega, ?_, findPrevScan_boundary p l _⟩
  rw [adjacentFind_eq_last_iff]
  intro k hk hk'
  rw [findPrevScan_run p l (current - 1) k hk (by omega)]
  rfl

/-- [range.chunk.by.view]/10: the specification determines the result
uniquely. -/
theorem FindPrevSpec.unique {p : α → α → Bool} {l : List α} {current i j : Nat}
    (hi : FindPrevSpec p l current i) (hj : FindPrevSpec p l current j) : i = j := by
  obtain ⟨hi1, hi2, hi3⟩ := hi
  obtain ⟨hj1, hj2, hj3⟩ := hj
  rw [adjacentFind_eq_last_iff] at hi2 hj2
  rcases Nat.lt_trichotomy i j with h | h | h
  · have h1 := hj3 (by omega)
    have h2 := hi2 (j - 1) (by omega) (by omega)
    rw [h1] at h2; cases h2
  · exact h
  · have h1 := hi3 (by omega)
    have h2 := hj2 (i - 1) (by omega) (by omega)
    rw [h1] at h2; cases h2

/-- [range.chunk.by.view]/3–5: `begin()`.  *Preconditions:*
`pred_.has_value()`.  *Returns:*
`iterator(*this, ranges::begin(base_), find-next(ranges::begin(base_)))`.
*Remarks:* the result is cached within the `chunk_by_view` for use on
subsequent calls; the second component is the view after the call.  `self`
is the address of `*this`. -/
def begin (self : Addr) (v : ChunkByView α) : Checked (ChunkByIterator × ChunkByView α) :=
  match v.pred with
  | none => .error .undefined
  | some _ =>
    match v.cachedBegin with
    | some it => pure (it, v)
    | none => do
      let nx ← findNext v (rbegin v.base)
      let it := ChunkByIterator.ctor self (rbegin v.base) nx
      pure (it, { v with cachedBegin := some it })

/-- [range.chunk.by.view]/5: the number of predicate invocations a call of
`begin()` performs: none when the result is cached. -/
def beginCost (v : ChunkByView α) : Nat :=
  match v.cachedBegin, v.pred with
  | none, some p => adjacentFind (fun k => !adjPred p v.base k) 0 v.base.length + 1
  | _, _ => 0

/-- [range.chunk.by.view]/6: `end()`: equivalent to
```
if constexpr (common_range<V>) {
  return iterator(*this, ranges::end(base_), ranges::end(base_));
} else { return default_sentinel; }
``` -/
def end_ (c : RangeConcepts) (self : Addr) (v : ChunkByView α) :
    EndResult ChunkByIterator Empty :=
  if c.common then .iterator (.ctor self (rend v.base) (rend v.base)) else .defaultSentinel

/-- [range.chunk.by.view]/5: after a successful `begin()`, a second call
returns the same iterator, leaves the view unchanged and invokes the
predicate no more. -/
theorem begin_cached {self : Addr} {v v' : ChunkByView α} {it : ChunkByIterator}
    (h : begin self v = .ok (it, v')) : begin self v' = .ok (it, v') ∧ beginCost v' = 0 := by
  unfold begin at h
  cases hp : v.pred with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    cases hc : v.cachedBegin with
    | some it0 =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [begin, beginCost, hp, hc, pure, Except.pure]
    | none =>
      simp only [hc, findNext, hp, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [begin, beginCost, pure, Except.pure]

end ChunkByView

/-! ## [range.chunk.by.iter] -/

namespace ChunkByIterator

/-- [range.chunk.by.iter] synopsis: `iterator_category` is
`input_iterator_tag`. -/
def iteratorCategory : IterTag := .input

/-- [range.chunk.by.iter]/1: `iterator_concept` is
`bidirectional_iterator_tag` if `V` models `bidirectional_range`, otherwise
`forward_iterator_tag`. -/
def iteratorConcept (V : RangeConcepts) : IterTag :=
  if V.bidirectional then .bidirectional else .forward

/-- [range.chunk.by.iter]/3–4: `operator*() const`.  *Preconditions:*
`current_` is not equal to `next_`.  *Returns:* `subrange(current_, next_)`
(the `value_type`). -/
def deref (it : ChunkByIterator) : Checked Subrange :=
  expects (it.current ≠ it.next) (pure ⟨it.current, it.next⟩)

/-- [range.chunk.by.iter]/5–6: `operator++()`.  *Preconditions:* `current_`
is not equal to `next_`.  *Effects:* equivalent to
`current_ = next_; next_ = parent_->find-next(current_); return *this;`.
`v` is `*parent_`. -/
def inc (v : ChunkByView α) (it : ChunkByIterator) : Checked ChunkByIterator :=
  expects (it.current ≠ it.next) do
    let nx ← v.findNext it.next
    pure { it with current := it.next, next := nx }

/-- [range.chunk.by.iter] synopsis: `operator--` requires
`bidirectional_range<V>`. -/
def decConstraint (V : RangeConcepts) : Bool := V.bidirectional

/-- [range.chunk.by.iter]/7: `operator--()`: equivalent to
`next_ = current_; current_ = parent_->find-prev(next_); return *this;`. -/
def dec (v : ChunkByView α) (it : ChunkByIterator) : Checked ChunkByIterator := do
  let cur ← v.findPrev it.current
  pure { it with next := it.current, current := cur }

/-- [range.chunk.by.iter] synopsis: `operator++(int)` and `operator--(int)`
are defaulted: they return the old value and apply the prefix operator. -/
def postInc (v : ChunkByView α) (it : ChunkByIterator) :
    Checked (ChunkByIterator × ChunkByIterator) := do
  let it' ← inc v it
  pure (it, it')

/-- [range.chunk.by.iter] synopsis: defaulted `operator--(int)`. -/
def postDec (v : ChunkByView α) (it : ChunkByIterator) :
    Checked (ChunkByIterator × ChunkByIterator) := do
  let it' ← dec v it
  pure (it, it')

/-- [range.chunk.by.iter]/8: `operator==(x, y)` returns
`x.current_ == y.current_`. -/
def eq (x y : ChunkByIterator) : Bool := x.current == y.current

/-- [range.chunk.by.iter]/9: `operator==(x, default_sentinel)` returns
`x.current_ == x.next_`. -/
def eqSentinel (x : ChunkByIterator) : Bool := x.current == x.next

/-- [range.chunk.by.iter]/3, /5, /9: `*` and `++` have their preconditions
satisfied exactly when the iterator does not compare equal to
`default_sentinel`. -/
theorem deref_ok_iff (it : ChunkByIterator) :
    (∃ s, deref it = .ok s) ↔ eqSentinel it = false := by
  unfold deref expects eqSentinel
  by_cases h : it.current = it.next
  · simp [h]
  · simp [h, pure, Except.pure]

end ChunkByIterator

/-! ## Driving the iterator protocol -/

namespace ChunkByView

/-- The range-based `for` loop over a `chunk_by_view` ([stmt.ranged]),
comparing against `default_sentinel` (equivalently, for a common range,
against the iterator returned by `end()`). -/
def collect (v : ChunkByView α) : Nat → ChunkByIterator → Checked (List (List α))
  | 0, _ => pure []
  | fuel + 1, it =>
    if it.eqSentinel then pure []
    else do
      let s ← it.deref
      let it' ← it.inc v
      let rest ← collect v fuel it'
      pure (s.elems v.base :: rest)

/-- Construct the view, call `begin()`, run the loop. -/
def traverse (base : List α) (pred : α → α → Bool) : Checked (List (List α)) := do
  let (b, v) ← begin 0 (ctor base pred)
  collect v (base.length + 1) b

/-- The loop run backwards from `end()` of a common, bidirectional base
with `--`, collecting the chunks in reverse. -/
def collectBack (v : ChunkByView α) : Nat → ChunkByIterator → Checked (List (List α))
  | 0, _ => pure []
  | fuel + 1, it =>
    if it.current == rbegin v.base then pure []
    else do
      let it' ← it.dec v
      let s ← it'.deref
      let rest ← collectBack v fuel it'
      pure (s.elems v.base :: rest)

/-- [range.chunk.by.overview]/2 example executed through `begin()`, `*`,
`++` and `== default_sentinel`. -/
example : (traverse [1, 2, 2, 3, 0, 4, 5, 2] (· ≤ ·)).toOption =
    some [[1, 2, 2, 3], [0, 4, 5], [2]] := by decide

/-- The same example traversed backwards with `--` from `end()`. -/
example :
    let v := ctor [1, 2, 2, 3, 0, 4, 5, 2] (· ≤ ·)
    (collectBack v 9 (ChunkByIterator.ctor 0 8 8)).toOption =
      some [[2], [0, 4, 5], [1, 2, 2, 3]] := by decide

#guard [[], [1], [1, 1], [3, 2, 1], [1, 2, 1, 2, 2, 0], [5, 5, 4, 6, 7, 1, 1]].all fun l =>
  (traverse l (· ≤ ·)).toOption = some (chunkBy (· ≤ ·) l) &&
  (traverse l (· == ·)).toOption = some (chunkBy (· == ·) l) &&
  (collectBack (ctor l (· < ·)) (l.length + 1)
      (ChunkByIterator.ctor 0 l.length l.length)).toOption = some (chunkBy (· < ·) l).reverse

/-- [range.chunk.by.view]/6: `end()` for a common and a non-common base;
the common-range end iterator compares equal to `default_sentinel`. -/
example :
    let v := ctor [1, 2, 0] (· ≤ ·)
    end_ { forward := true, bidirectional := false, randomAccess := false, common := true,
           sized := false, approximatelySized := false, sizedSentinel := false,
           sizedIter := false, threeWayComparableIter := false, indirectlySwappable := false }
      7 v = .iterator { parent := some 7, current := 3, next := 3 } ∧
    (ChunkByIterator.ctor 7 3 3).eqSentinel = true := by
  constructor <;> rfl

/-- [range.chunk.by.view]/3, /7, /9 and [range.chunk.by.iter]/3: violated
preconditions. -/
example :
    let v : ChunkByView Nat := { base := [1, 2], pred := none }
    (begin 0 v).toOption.isNone ∧ (findNext v 0).toOption.isNone ∧
    (findPrev v 1).toOption.isNone ∧
    (findPrev (ctor [1, 2] (· ≤ ·)) 0).toOption.isNone ∧
    (ChunkByIterator.deref { current := 2, next := 2 }).toOption.isNone := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end ChunkByView

end CppStd.Ranges.Part07
