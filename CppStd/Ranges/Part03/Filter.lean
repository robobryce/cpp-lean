import CppStd.Ranges.Part03.Basic

/-!
# [range.filter]

`views::filter`, `filter_view`, `filter_view::iterator` and
`filter_view::sentinel`.
-/

namespace CppStd.Ranges.Part03

/-! ## [range.filter.overview] -/

/-- An adaptor whose call `views::X(E, P)` is expression-equivalent to the
construction `X_view(E, P)` of the corresponding view through its deduction
guide `X_view(R&&, P) -> X_view<views::all_t<R>, P>`: the view's base is
`views::all(E)` and its second member is `P`
([range.filter.overview]/2, [range.transform.overview]/2,
[range.take.while.overview]/2, [range.drop.while.overview]/2). -/
def adaptorCall {R V P View : Type} (all : R → V) (ctor : V → P → View) (e : R) (p : P) : View :=
  ctor (all e) p

/-- [range.range]: traversal from the end position yields no elements. -/
theorem Rng.listFrom_end {I S E : Type} (r : Rng I S E) (fin : r.Finite) (i : I)
    (h : r.eqSent i r.end_ = true) : r.listFrom fin i = [] := by
  rw [Rng.listFrom]; simp [h]

/-- [range.range]: traversal from a non-end position yields `*i` followed by
the traversal from `++i`. -/
theorem Rng.listFrom_cons {I S E : Type} (r : Rng I S E) (fin : r.Finite) (i : I)
    (h : ¬ r.eqSent i r.end_ = true) :
    r.listFrom fin i = r.deref i :: r.listFrom fin (r.next i) := by
  rw [Rng.listFrom]; simp [h]

/-! ## [range.filter.view] -/

/-- [range.filter.view] (synopsis): the template is constrained by
`input_range<V>`, `indirect_unary_predicate<Pred, iterator_t<V>>`,
`view<V>` and `is_object_v<Pred>`. -/
def FilterView.templateConstraint (inputRange indirectUnaryPredicate isView : Bool)
    (pred : CppType) : Bool :=
  inputRange && indirectUnaryPredicate && isView && pred.isObjectType

/-- [range.filter.view] (synopsis): the exposition-only members
`V base_ = V()` and *movable-box*`<Pred> pred_`, together with the cached
result of `begin()` that [range.filter.view]/5 requires. The underlying view
is given by its range model; the predicate by its (regular,
[concepts.equality]) truth function on elements. -/
structure FilterView (I S E : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `pred_`. -/
  pred_ : MovableBox (E → Bool)
  /-- The cache of [range.filter.view]/5. -/
  cache : NonPropCache I := ⟨none⟩

/-- [range.filter.view] (synopsis): *iterator*`<Const>`: the exposition-only
members `current_` and `parent_`. `P` is the type of addresses of the parent
view; `none` is the null pointer. -/
structure FilterView.Iterator (P I : Type) where
  /-- The exposition-only member `current_`. -/
  current : I
  /-- The exposition-only member `parent_` (`nullptr` by default). -/
  parent : Option P := none
  deriving DecidableEq, Repr

/-- [range.filter.sentinel] (synopsis): *sentinel*`<Const>`: the
exposition-only member `end_`. -/
structure FilterView.Sentinel (S : Type) where
  /-- The exposition-only member `end_`. -/
  end_ : S
  deriving DecidableEq, Repr

namespace FilterView

variable {P I S E : Type}

/-- [range.filter.view] (synopsis): the defaulted default constructor
requires `default_initializable<V> && default_initializable<Pred>`. -/
def defaultCtorUsable (vt : ViewType) (predDefaultInit : Bool) : Bool :=
  vt.defaultInit && predDefaultInit

/-- [range.filter.view]/1 *Effects*: `filter_view(V base, Pred pred)`
initializes `base_` with `std::move(base)` and `pred_` with
`std::move(pred)`. The cache starts empty. -/
def ctor (base : Rng I S E) (pred : E → Bool) : FilterView I S E :=
  { base_ := base, pred_ := some pred }

/-- [range.filter.view] (synopsis): `base() const &` (requires
`copy_constructible<V>`) returns `base_`; `base() &&` returns
`std::move(base_)`. -/
def base (v : FilterView I S E) : Rng I S E := v.base_

/-- [range.filter.view] (synopsis): usability of the `base()` overloads by
value category of the object expression. -/
def baseUsable (vt : ViewType) (objCat : ValueCategory) : Bool :=
  if objCat = .lvalue then vt.copyConstructible else true

/-- [range.filter.view]/2 *Effects*: `pred()` is equivalent to
`return *pred_;`. Dereferencing a valueless box is undefined
([range.move.wrap], [optional.observe]). -/
def pred (v : FilterView I S E) : Outcome (E → Bool) :=
  match v.pred_ with
  | some p => .ok p
  | none => .ub

/-- [range.filter.view]/3–5: `iterator<false> begin()`.
*Preconditions*: `pred_.has_value()` is `true` (otherwise undefined
behavior). *Returns*: `{*this, ranges::find_if(base_, ref(*pred_))}`.
*Remarks*: when `filter_view` models `forward_range` (`forward`), the result
is cached within the view for use on subsequent calls, so those are constant
time. `self` is the address of `*this`. Returns the iterator and the new
state of the view. -/
def begin (self : P) (forward : Bool) (v : FilterView I S E) (fin : v.base_.Finite) :
    Outcome (Iterator P I × FilterView I S E) :=
  match v.pred_ with
  | none => .ub
  | some p =>
    match v.cache.val with
    | some c => .ok (⟨c, some self⟩, v)
    | none =>
      let i := v.base_.findIf fin p v.base_.begin
      .ok (⟨i, some self⟩, if forward then { v with cache := ⟨some i⟩ } else v)

/-- [range.filter.view] (synopsis), /6: the const overloads
`iterator<true> begin() const` and `sentinel<true> end() const` require
`input_range<const V> && !forward_range<const V> &&
indirect_unary_predicate<const Pred, iterator_t<const V>>`. -/
def hasConstBeginEnd (vt : ViewType) (constPredOk : Bool) : Bool :=
  match vt.const with
  | some c => c.models .input && !c.models .forward && constPredOk
  | none => false

/-- [range.filter.view]/6–7: `iterator<true> begin() const`.
*Preconditions*: `pred_.has_value()`. *Returns*:
`{*this, ranges::find_if(base_, ref(*pred_))}`. This overload does not
cache: the view is unchanged. -/
def beginConst (self : P) (v : FilterView I S E) (fin : v.base_.Finite) :
    Outcome (Iterator P I) :=
  match v.pred_ with
  | none => .ub
  | some p => .ok ⟨v.base_.findIf fin p v.base_.begin, some self⟩

/-- [range.filter.view] (synopsis): `end()` returns an *iterator*`<false>`
if `common_range<V>`, otherwise a *sentinel*`<false>`. -/
def endIsIterator (vt : ViewType) : Bool := vt.nonConst.common

/-- [range.filter.view] (synopsis): `end()` for `common_range<V>` (the
sentinel type is the iterator type):
`iterator<false>{*this, ranges::end(base_)}`. -/
def endCommon (self : P) (v : FilterView I I E) : Iterator P I := ⟨v.base_.end_, some self⟩

/-- [range.filter.view] (synopsis): `end()` otherwise, and `end() const`:
`sentinel{*this}`, which by [range.filter.sentinel]/2 holds
`ranges::end(base_)`. -/
def endSentinel (v : FilterView I S E) : Sentinel S := ⟨v.base_.end_⟩

/-- The invariant of the cache of [range.filter.view]/5: a cached value is
the result `begin()` would compute. It holds as long as the elements are not
modified so as to change the predicate ([range.filter.iterator]/1). -/
def CacheValid (v : FilterView I S E) (fin : v.base_.Finite) : Prop :=
  ∀ c, v.cache.val = some c → ∃ p, v.pred_ = some p ∧ c = v.base_.findIf fin p v.base_.begin

/-- [range.filter.view]/1: a newly constructed view has a valid (empty) cache. -/
theorem ctor_cacheValid (b : Rng I S E) (p : E → Bool) (fin : b.Finite) :
    (ctor b p).CacheValid fin := by
  intro c h; simp [ctor] at h

/-- [range.filter.view]/3: `begin()` is undefined exactly when `pred_` has
no value. -/
theorem begin_defined_iff (self : P) (fw : Bool) (v : FilterView I S E) (fin : v.base_.Finite) :
    (begin self fw v fin).isDefined = v.pred_.isSome := by
  unfold begin
  cases v.pred_ with
  | none => rfl
  | some p => cases v.cache.val <;> rfl

/-- [range.filter.view]/4: with a valid cache, `begin()` returns
`{*this, ranges::find_if(base_, ref(*pred_))}` and leaves `base_` and
`pred_` unchanged. -/
theorem begin_returns (self : P) (fw : Bool) (v : FilterView I S E) (fin : v.base_.Finite)
    (hc : v.CacheValid fin) (p : E → Bool) (hp : v.pred_ = some p) :
    ∃ v', begin self fw v fin = .ok (⟨v.base_.findIf fin p v.base_.begin, some self⟩, v') ∧
      v'.base_ = v.base_ ∧ v'.pred_ = v.pred_ := by
  unfold begin
  rw [hp]
  cases hcache : v.cache.val with
  | none => cases fw <;> exact ⟨_, rfl, rfl, by simp [hp]⟩
  | some c =>
    obtain ⟨q, hq, rfl⟩ := hc c hcache
    rw [hp] at hq; cases hq
    exact ⟨v, rfl, rfl, hp⟩

/-- [range.filter.view]/5: when the view models `forward_range`, `begin()`
leaves the result cached in the view, so a subsequent call returns the same
iterator without recomputation (it reads the cache). -/
theorem begin_caches (self : P) (v : FilterView I S E) (fin : v.base_.Finite)
    (hc : v.CacheValid fin) (p : E → Bool) (hp : v.pred_ = some p) :
    ∃ it v', begin self true v fin = .ok (it, v') ∧ v'.cache.val = some it.current ∧
      ∀ fin', begin self true v' fin' = .ok (it, v') := by
  unfold begin
  rw [hp]
  cases hcache : v.cache.val with
  | none =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro fin'; simp [hp]
  | some c =>
    refine ⟨_, _, rfl, hcache, ?_⟩
    intro fin'; simp [hp, hcache]

/-- [range.filter.view]/7 (note): the const `begin` computes the same
iterator as the non-const one (and does not touch the cache). -/
theorem beginConst_eq (self : P) (v : FilterView I S E) (fin : v.base_.Finite)
    (p : E → Bool) (hp : v.pred_ = some p) :
    beginConst self v fin = .ok ⟨v.base_.findIf fin p v.base_.begin, some self⟩ := by
  simp [beginConst, hp]

/-! ## [range.filter.iterator] -/

/-- [range.filter.iterator]/1 (note): modification of the element a
`filter_view::iterator` denotes can result in undefined behavior if the
underlying range is a `forward_range` and the resulting value does not
satisfy the filter predicate when the predicate is next evaluated for that
element ([concepts.equality]). -/
def modifyElementBehavior (forwardRange satisfiesAfterwards : Bool) : BehaviorClass :=
  if forwardRange && !satisfiesAfterwards then .undefined else .defined

/-- [range.filter.iterator]/2: `iterator::iterator_concept`:
`input_iterator_tag` if `Const` is `true`; otherwise
`bidirectional_iterator_tag` if `V` models `bidirectional_range`; otherwise
`forward_iterator_tag` if `V` models `forward_range`; otherwise
`input_iterator_tag`. -/
def iteratorConcept (c : Bool) (vt : ViewType) : IterTag :=
  if c then .input
  else if vt.nonConst.models .bidirectional then .bidirectional
  else if vt.nonConst.models .forward then .forward
  else .input

/-- [range.filter.iterator]/3: the member `iterator_category` is declared if
and only if *Base* models `forward_range` (`none` = not declared). With
`C = iterator_traits<iterator_t<Base>>::iterator_category`: it denotes
`bidirectional_iterator_tag` if `C` models
`derived_from<bidirectional_iterator_tag>`; otherwise `forward_iterator_tag`
if `C` models `derived_from<forward_iterator_tag>`; otherwise `C`. -/
def iteratorCategory (c : Bool) (vt : ViewType) : Option IterTag :=
  match vt.maybeConst c with
  | none => none
  | some b =>
    if b.models .forward then
      some (if b.category.derivedFrom .bidirectional then .bidirectional
            else if b.category.derivedFrom .forward then .forward
            else b.category)
    else none

/-- [range.filter.iterator]/2: a filter iterator is never stronger than
bidirectional. -/
theorem iteratorConcept_le (c : Bool) (vt : ViewType) :
    (iteratorConcept c vt).rank ≤ IterTag.bidirectional.rank := by
  unfold iteratorConcept; repeat' split
  all_goals simp [IterTag.rank]

/-- [range.filter.iterator]/3: `iterator_category`, when declared, is never
stronger than bidirectional. -/
theorem iteratorCategory_le (c : Bool) (vt : ViewType) (t : IterTag)
    (h : iteratorCategory c vt = some t) : t.rank ≤ IterTag.bidirectional.rank := by
  unfold iteratorCategory at h
  split at h
  · cases h
  · rename_i b _
    split at h
    · cases h
      repeat' split
      · simp
      · simp [IterTag.rank]
      · rename_i h1 _
        simp [IterTag.derivedFrom] at h1; omega
    · cases h

/-- [range.filter.view]/6, [range.filter.iterator]/3: the const iterator
exists only when `const V` is not a `forward_range`, so *iterator*`<true>`
never declares `iterator_category`. -/
theorem iteratorCategory_const (vt : ViewType) (ok : Bool)
    (h : hasConstBeginEnd vt ok = true) : iteratorCategory true vt = none := by
  unfold hasConstBeginEnd at h
  unfold iteratorCategory ViewType.maybeConst
  cases hc : vt.const with
  | none => simp
  | some c => simp [hc] at h; simp [h.1.2]

/-- [range.filter.iterator] (synopsis): `value_type` is
`range_value_t<Base>` and `difference_type` is `range_difference_t<Base>`;
both are inherited from *Base* = *maybe-const*`<Const, V>`, which must be a
range. -/
def Iterator.baseType (c : Bool) (vt : ViewType) : Option RangeType := vt.maybeConst c

/-- [range.filter.iterator] (synopsis): the defaulted default constructor
requires `default_initializable<iterator_t<Base>>`. -/
def Iterator.defaultCtorUsable (b : RangeType) : Bool := b.iterDefaultInit

/-- [range.filter.iterator] (synopsis): the default member initializers:
`current_ = iterator_t<Base>()`, `parent_ = nullptr`. -/
def Iterator.default (valueInit : I) : Iterator P I := { current := valueInit }

/-- [range.filter.iterator]/4 *Effects*: *iterator*`(Parent& parent,
iterator_t<Base> current)` initializes `current_` with `std::move(current)`
and `parent_` with `addressof(parent)`. -/
def Iterator.ctor (parent : P) (current : I) : Iterator P I := ⟨current, some parent⟩

/-- [range.filter.iterator]/5: the converting constructor requires
`Const && convertible_to<iterator_t<V>, iterator_t<Base>>`. -/
def Iterator.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.iterConvertibleToConst

/-- [range.filter.iterator]/5 *Effects*: *iterator*`(iterator<!Const> i)`
initializes `parent_` with `i.parent_` and `current_` with
`std::move(i.current_)`. `conv` is the conversion of the iterator. -/
def Iterator.convert {I' : Type} (conv : I → I') (i : Iterator P I) : Iterator P I' :=
  ⟨conv i.current, i.parent⟩

/-- [range.filter.iterator]/6–7 *Effects*: `base() const &` is equivalent to
`return current_;` and `base() &&` to `return std::move(current_);`. -/
def Iterator.base (it : Iterator P I) : I := it.current

/-- [range.filter.iterator]/8 *Effects*: `operator*` is equivalent to
`return *current_;`. -/
def Iterator.deref (ops : IterOps I S E) (it : Iterator P I) : E := ops.deref it.current

/-- [range.filter.iterator]/9: `operator->` requires
*has-arrow*`<iterator_t<Base>> && copyable<iterator_t<Base>>`. -/
def Iterator.arrowRequires (b : RangeType) : Bool := b.iterHasArrow && b.iterCopyable

/-- [range.filter.iterator]/9 *Effects*: `operator->` is equivalent to
`return current_;`. -/
def Iterator.arrow (it : Iterator P I) : I := it.current

/-- The object `*parent_`; dereferencing a null `parent_` is undefined
([expr.unary.op]). `mem` gives the view at an address. -/
def Iterator.parentObj (mem : P → FilterView I S E) (it : Iterator P I) :
    Outcome (FilterView I S E) :=
  match it.parent with
  | some a => .ok (mem a)
  | none => .ub

/-- [range.filter.iterator]/10 *Effects*: `operator++` is equivalent to
`current_ = ranges::find_if(std::move(++current_),
ranges::end(parent_->base_), ref(*parent_->pred_)); return *this;`,
for the parent view `par` = `*parent_`. -/
def Iterator.incIn (par : FilterView I S E) (fin : par.base_.Finite) (it : Iterator P I) :
    Outcome (Iterator P I) :=
  match par.pred_ with
  | none => .ub
  | some p => .ok { it with current := par.base_.findIf fin p (par.base_.next it.current) }

/-- [range.filter.iterator]/10: `operator++`, looking the parent up through
`parent_` (undefined if null). -/
def Iterator.inc (mem : P → FilterView I S E) (fin : ∀ a, (mem a).base_.Finite)
    (it : Iterator P I) : Outcome (Iterator P I) :=
  match it.parent with
  | none => .ub
  | some a => Iterator.incIn (mem a) (fin a) it

/-- [range.filter.iterator]/11 *Effects*: `void operator++(int)` is
equivalent to `++*this`; nothing is returned. -/
def Iterator.postIncVoid (par : FilterView I S E) (fin : par.base_.Finite)
    (it : Iterator P I) : Outcome (Iterator P I) := Iterator.incIn par fin it

/-- [range.filter.iterator] (synopsis): the overload
`iterator operator++(int) requires forward_range<Base>`. -/
def Iterator.postIncRequires (b : RangeType) : Bool := b.models .forward

/-- [range.filter.iterator] (synopsis): `iterator operator++(int)` for
forward ranges: returns the old value and increments. Result: (returned
copy, new `*this`). -/
def Iterator.postInc (par : FilterView I S E) (fin : par.base_.Finite) (it : Iterator P I) :
    Outcome (Iterator P I × Iterator P I) :=
  (Iterator.incIn par fin it).map fun it' => (it, it')

/-- `--` applied `k` times ([iterator.concept.bidir]). -/
def iterPrev (ops : IterOps I S E) : Nat → I → I
  | 0, i => i
  | k + 1, i => iterPrev ops k (ops.prev i)

/-- [range.filter.iterator]/12: `operator--` requires
`bidirectional_range<Base>`. -/
def Iterator.decRequires (b : RangeType) : Bool := b.models .bidirectional

/-- [range.filter.iterator]/12 *Effects*: `operator--` is equivalent to
`do --current_; while (!invoke(*parent_->pred_, *current_)); return *this;`.
As a relation: the new `current_` is reached by `k ≥ 1` decrements, it
satisfies the predicate, and no position passed on the way does. -/
def Iterator.DecTo (ops : IterOps I S E) (p : E → Bool) (cur cur' : I) : Prop :=
  ∃ k, 0 < k ∧ cur' = iterPrev ops k cur ∧ p (ops.deref cur') = true ∧
    ∀ j, 0 < j → j < k → p (ops.deref (iterPrev ops j cur)) = false

/-- [range.filter.iterator]/12: the `do … while` loop of `operator--`, run
for at most `fuel` iterations (`none` if it has not finished by then). -/
def Iterator.decFuel (ops : IterOps I S E) (p : E → Bool) : Nat → I → Option I
  | 0, _ => none
  | n + 1, i =>
    let j := ops.prev i
    if p (ops.deref j) then some j else Iterator.decFuel ops p n j

/-- [range.filter.iterator]/12: `operator--` on an iterator, given the
parent view; `none` if the loop does not finish within `fuel` steps. -/
def Iterator.dec (par : FilterView I S E) (fuel : Nat) (it : Iterator P I) :
    Outcome (Option (Iterator P I)) :=
  match par.pred_ with
  | none => .ub
  | some p => .ok ((Iterator.decFuel par.base_.toIterOps p fuel it.current).map
      fun c => { it with current := c })

/-- [range.filter.iterator] (synopsis): `iterator operator--(int) = default`
(usable when `operator--` is): returns the old value and decrements.
Result: (returned copy, new `*this`). -/
def Iterator.postDec (par : FilterView I S E) (fuel : Nat) (it : Iterator P I) :
    Outcome (Option (Iterator P I × Iterator P I)) :=
  (Iterator.dec par fuel it).map fun o => o.map fun it' => (it, it')

/-- [range.filter.iterator]/12: the loop computes the specified result. -/
theorem Iterator.decFuel_sound (ops : IterOps I S E) (p : E → Bool) (n : Nat) (i j : I)
    (h : Iterator.decFuel ops p n i = some j) : Iterator.DecTo ops p i j := by
  induction n generalizing i with
  | zero => simp [Iterator.decFuel] at h
  | succ n ih =>
    simp only [Iterator.decFuel] at h
    split at h
    · rename_i hp
      cases h
      exact ⟨1, by omega, rfl, hp, fun j h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨k, hk, hc, hpj, hmin⟩ := ih _ h
      refine ⟨k + 1, by omega, hc, hpj, ?_⟩
      intro m hm1 hm2
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simpa [iterPrev] using hp
        | succ m => exact hmin (m + 1) (by omega) (by omega)

/-- [range.filter.iterator]/12: the result of `operator--` is uniquely
determined. -/
theorem Iterator.DecTo_unique (ops : IterOps I S E) (p : E → Bool) (i a b : I)
    (ha : Iterator.DecTo ops p i a) (hb : Iterator.DecTo ops p i b) : a = b := by
  obtain ⟨k₁, h1, rfl, hp1, hm1⟩ := ha
  obtain ⟨k₂, h2, rfl, hp2, hm2⟩ := hb
  rcases Nat.lt_trichotomy k₁ k₂ with h | h | h
  · have := hm2 k₁ h1 h; rw [this] at hp1; cases hp1
  · rw [h]
  · have := hm1 k₂ h2 h; rw [this] at hp2; cases hp2

/-- [range.filter.iterator]/13: `operator==` requires
`equality_comparable<iterator_t<Base>>`. -/
def Iterator.eqRequires (b : RangeType) : Bool := b.iterEqComparable

/-- [range.filter.iterator]/13 *Effects*: `operator==(x, y)` is equivalent
to `return x.current_ == y.current_;`. -/
def Iterator.eq (ops : IterOps I S E) (x y : Iterator P I) : Bool := ops.eq x.current y.current

/-- [range.filter.iterator]/14 *Effects*: `iter_move(i)` is equivalent to
`return ranges::iter_move(i.current_);`; `iterMove` is `ranges::iter_move`
on the underlying iterator. -/
def Iterator.iterMove {E' : Type} (iterMove : I → E') (i : Iterator P I) : E' :=
  iterMove i.current

/-- [range.filter.iterator]/15: `iter_swap` requires
`indirectly_swappable<iterator_t<Base>>`. -/
def Iterator.iterSwapRequires (b : RangeType) : Bool := b.iterSwappable

/-- [range.filter.iterator]/15 *Effects*: `iter_swap(x, y)` is equivalent to
`ranges::iter_swap(x.current_, y.current_)`; `iterSwap` is that operation as
a transformer of the program state `σ`. -/
def Iterator.iterSwap {σ : Type} (iterSwap : I → I → σ → σ) (x y : Iterator P I) : σ → σ :=
  iterSwap x.current y.current

/-! ## [range.filter.sentinel] -/

/-- [range.filter.sentinel]/1: the converting constructor requires
`Const && convertible_to<sentinel_t<V>, sentinel_t<Base>>`. -/
def Sentinel.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.sentConvertibleToConst

/-- [range.filter.sentinel]/1 *Effects*: *sentinel*`(sentinel<!Const> other)`
initializes `end_` with `std::move(other.end_)`. -/
def Sentinel.convert {S' : Type} (conv : S → S') (other : Sentinel S) : Sentinel S' :=
  ⟨conv other.end_⟩

/-- [range.filter.sentinel]/2 *Effects*: *sentinel*`(Parent& parent)`
initializes `end_` with `ranges::end(parent.base_)`. -/
def Sentinel.ctor (parent : FilterView I S E) : Sentinel S := ⟨parent.base_.end_⟩

/-- [range.filter.sentinel]/3 *Effects*: `base()` is equivalent to
`return end_;`. -/
def Sentinel.base (s : Sentinel S) : S := s.end_

/-- [range.filter.sentinel]/4 *Effects*: `operator==(x, y)` for an
*iterator*`<OtherConst>` `x` and a sentinel `y` is equivalent to
`return x.current_ == y.end_;` (requires
`sentinel_for<sentinel_t<Base>, iterator_t<maybe-const<OtherConst, V>>>`,
which is what makes `eqSent` available). -/
def Sentinel.eq (ops : IterOps I S E) (x : Iterator P I) (y : Sentinel S) : Bool :=
  ops.eqSent x.current y.end_

/-- [range.filter.view] (synopsis), [range.filter.sentinel]/2: `end()`
returns the sentinel built from `*this`. -/
theorem endSentinel_eq_ctor (v : FilterView I S E) : endSentinel v = Sentinel.ctor v := rfl

/-! ## The sequence a `filter_view` denotes -/

/-- The range a `filter_view` with predicate `p` presents, as given by its
members: `begin()` is `find_if(base_, pred)` ([range.filter.view]/4), `++`
is [range.filter.iterator]/10, `*` is [range.filter.iterator]/8 and
comparison with the end is [range.filter.sentinel]/4. -/
def rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) : Rng I S E :=
  { toIterOps := { b.toIterOps with next := fun i => b.findIf fin p (b.next i) }
    begin := b.findIf fin p b.begin
    end_ := b.end_ }

/-- [range.filter.overview]: The filtered range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (p : E → Bool) : (rng b fin p).Finite where
  dist := fin.dist
  step i h := by
    have h1 := fin.step i h
    have h2 := b.findIf_dist_le fin p (b.next i)
    exact Nat.lt_of_le_of_lt h2 h1

/-- [range.filter.overview]: `rng` agrees with the member specifications: its `begin` is the iterator
returned by `begin()`, and its `next` is `operator++`. -/
theorem rng_agrees (self : P) (v : FilterView I S E) (fin : v.base_.Finite) (p : E → Bool)
    (hp : v.pred_ = some p) (it : Iterator P I) :
    beginConst self v fin = .ok ⟨(rng v.base_ fin p).begin, some self⟩ ∧
    Iterator.incIn v fin it = .ok { it with current := (rng v.base_ fin p).next it.current } := by
  simp [beginConst, Iterator.incIn, hp, rng]

/-- [range.filter.overview]: From the result of `find_if` on, the filtered range lists the underlying
elements from `i` on that satisfy the predicate. -/
theorem listFrom_rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) (i : I) :
    (rng b fin p).listFrom (rngFinite b fin p) (b.findIf fin p i) =
      (b.listFrom fin i).filter p := by
  induction hn : fin.dist i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst hn
    rw [Rng.findIf]
    by_cases h : b.eqSent i b.end_ = true
    · have h' : (rng b fin p).eqSent i (rng b fin p).end_ = true := h
      rw [dif_pos h, Rng.listFrom_end _ _ _ h', Rng.listFrom_end _ _ _ h]; rfl
    · have h' : ¬ (rng b fin p).eqSent i (rng b fin p).end_ = true := h
      have hstep := fin.step i (by simpa using h)
      rw [dif_neg h]
      by_cases hp : p (b.deref i) = true
      · rw [if_pos hp, Rng.listFrom_cons _ _ _ h', Rng.listFrom_cons _ _ _ h,
          List.filter_cons_of_pos hp]
        show b.deref i :: (rng b fin p).listFrom (rngFinite b fin p)
          (b.findIf fin p (b.next i)) = _
        rw [ih _ hstep _ rfl]
      · rw [if_neg hp, ih _ hstep _ rfl, Rng.listFrom_cons _ _ _ h,
          List.filter_cons_of_neg hp]

/-- [range.filter.overview]/1: `filter_view` presents a view of the elements
of an underlying sequence that satisfy a predicate: iterating the view
yields exactly the underlying elements satisfying the predicate, in order. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    (rng b fin p).toList (rngFinite b fin p) = (b.toList fin).filter p :=
  listFrom_rng b fin p b.begin

/-- [alg.find] via [range.filter.view]/4: the iterator returned by `begin()`
is at the end or denotes an element satisfying the predicate. -/
theorem begin_satisfies (b : Rng I S E) (fin : b.Finite) (p : E → Bool) :
    b.eqSent (rng b fin p).begin b.end_ = true ∨ p (b.deref (rng b fin p).begin) = true :=
  b.findIf_spec fin p b.begin

/-- [range.filter.overview]/3 (example): filtering `{0, 1, 2, 3, 4, 5, 6}`
with `0 == i % 2` prints `0 2 4 6`. -/
def exampleEvens : List Nat :=
  let b := Rng.ofList [0, 1, 2, 3, 4, 5, 6]
  (rng b (Rng.ofListFinite _) (fun i => 0 == i % 2)).toList (rngFinite _ _ _)

#guard exampleEvens = [0, 2, 4, 6]

/-- [range.filter.overview]: The same example through the members themselves: `begin()`, then
`operator++` until `operator==` with `end()`'s sentinel, dereferencing. -/
def exampleEvensByMembers : Outcome (List Nat) := do
  let v := ctor (Rng.ofList [0, 1, 2, 3, 4, 5, 6]) (fun i => 0 == i % 2)
  let fin := Rng.ofListFinite [0, 1, 2, 3, 4, 5, 6]
  let (it0, _) ← begin () true v fin
  let s := endSentinel v
  let mut it := it0
  let mut out := []
  for _ in [0:7] do
    if Sentinel.eq v.base_.toIterOps it s then break
    out := out ++ [Iterator.deref v.base_.toIterOps it]
    it ← Iterator.inc (fun _ => v) (fun _ => fin) it
  return out

#guard exampleEvensByMembers.toOption = some [0, 2, 4, 6]

/-- [range.filter.iterator]/12 (example): decrementing from the end of the
filtered `{0,…,6}` reaches position 6, and from there position 4. -/
example : Iterator.decFuel (Rng.ofList [0, 1, 2, 3, 4, 5, 6]).toIterOps
      (fun i => 0 == i % 2) 7 7 = some 6 ∧
    Iterator.decFuel (Rng.ofList [0, 1, 2, 3, 4, 5, 6]).toIterOps
      (fun i => 0 == i % 2) 7 6 = some 4 := by decide

end FilterView

end CppStd.Ranges.Part03
