import CppStd.Ranges.Part06.Adjacent
import CppStd.Ranges.Part06.ZipTransform

/-!
# [range.adjacent.transform] Adjacent transform view
-/

namespace CppStd.Ranges.Part06

/-! ## [range.adjacent.transform.overview] -/

/-- [range.adjacent.transform.overview]/2 What
`views::adjacent_transform<N>(E, F)` is expression-equivalent to. -/
inductive AdjacentTransformExpansion (E T : Type) where
  /-- `((void)E, views::zip_transform(F))`, except that the evaluations of
  `E` and `F` are indeterminately sequenced; `inner` is the meaning of
  `views::zip_transform(F)` ([range.zip.transform.overview]/2). -/
  | discardThenZipTransform (e : E) (inner : ZipTransformExpansion E T)
  /-- `adjacent_transform_view<views::all_t<decltype((E))>,
  decay_t<decltype((F))>, N>(E, F)`. -/
  | adjacentTransformView (viewT funT : T) (N : Nat) (e f : E)
  deriving Repr, DecidableEq

/-- [range.adjacent.transform.overview]/2 The range adaptor object
`views::adjacent_transform<N>`; `allT e` is `views::all_t<decltype((e))>`,
`decayT f` is `decay_t<decltype((f))>`, `fd` describes that type as a
nullary callable. -/
def viewsAdjacentTransform {E T : Type} (allT decayT : E → T) (isForward : E → Bool)
    (fd : E → NullaryCallableTraits T) (N : Nat) (e f : E) : AdjacentTransformExpansion E T :=
  if N = 0 ∧ isForward e = true then .discardThenZipTransform e (viewsZipTransform f (fd f) [])
  else .adjacentTransformView (allT e) (decayT f) N e f

/-- [range.adjacent.transform.overview]/2 The evaluation orders the first
bullet allows for the two operand evaluations: `E` and `F` are
indeterminately sequenced ([intro.execution]), so either may come first
but they do not interleave. -/
def adjacentTransformZeroOrders {Ev : Type} (evalE evalF : Ev) : List (List Ev) :=
  [[evalE, evalF], [evalF, evalE]]

/-- [range.adjacent.transform.overview]/2 For `N > 0` the adaptor always
constructs an `adjacent_transform_view`. -/
theorem viewsAdjacentTransform_pos {E T : Type} (allT decayT : E → T) (isForward : E → Bool)
    (fd : E → NullaryCallableTraits T) (N : Nat) (e f : E) (h : 0 < N) :
    viewsAdjacentTransform allT decayT isForward fd N e f =
      .adjacentTransformView (allT e) (decayT f) N e f := by
  unfold viewsAdjacentTransform
  rw [ite_eq_right_iff]
  omega

example : viewsAdjacentTransform (T := String) id id (fun _ => true)
    (fun _ => ⟨true, true, "int", true⟩) 0 "v" "f" =
    .discardThenZipTransform "v" (.discardThenEmpty "f" "int") := by decide

/-! ## [range.adjacent.transform.view] -/

/-- [range.adjacent.transform.view] The constraints on the template
arguments of `adjacent_transform_view<V, F, N>`; the `CallableTraits`
fields are read with the argument pack
*`REPEAT`*`(range_reference_t<V>, N)...`. -/
def adjacentTransformViewConstraints (v : ViewTraits) (f : CallableTraits) (N : Nat) : Bool :=
  v.nonConst.isForward && f.moveConstructible && v.isView && decide (N > 0) && f.isObject &&
    f.regularInvocable && f.canReferenceResult

/-- [range.adjacent.transform.view] The template constraints include those
of the underlying `adjacent_view<V, N>`. -/
theorem adjacentTransformViewConstraints_inner (v : ViewTraits) (f : CallableTraits) (N : Nat)
    (h : adjacentTransformViewConstraints v f N = true) : adjacentViewConstraints v N = true := by
  simp only [adjacentTransformViewConstraints, adjacentViewConstraints, Bool.and_eq_true] at *
  exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩

/-- [range.adjacent.transform.view] Which constrained members of
`adjacent_transform_view` participate. -/
structure AdjacentTransformViewMembers where
  /-- `base() const &` : `requires copy_constructible<V>`. -/
  baseCopy : Bool
  /-- `base() &&`. -/
  baseMove : Bool
  /-- `begin()`. -/
  beginNonConst : Bool
  /-- `begin() const` : `requires range<const InnerView> &&
  regular_invocable<const F&, REPEAT(range_reference_t<const V>, N)...>`. -/
  beginConst : Bool
  /-- `end()`. -/
  endNonConst : Bool
  /-- `end() const` : same constraint as `begin() const`. -/
  endConst : Bool
  /-- `size()` : `requires sized_range<InnerView>`. -/
  sizeNonConst : Bool
  /-- `size() const` : `requires sized_range<const InnerView>`. -/
  sizeConst : Bool
  /-- `reserve_hint()` : `requires approximately_sized_range<InnerView>`. -/
  reserveHintNonConst : Bool
  /-- `reserve_hint() const` :
  `requires approximately_sized_range<const InnerView>`. -/
  reserveHintConst : Bool
  deriving Repr, DecidableEq

/-- [range.adjacent.transform.view] The requires-clauses of the synopsis;
`v` describes `V`, `inner` describes *`InnerView`* = `adjacent_view<V, N>`
(see `adjacentViewTraits`). -/
def adjacentTransformViewMembers (v : ViewTraits) (f : CallableTraits) (inner : ViewTraits) :
    AdjacentTransformViewMembers where
  baseCopy := v.copyConstructible
  baseMove := true
  beginNonConst := true
  beginConst := inner.const.isSome && f.regularInvocableConst
  endNonConst := true
  endConst := inner.const.isSome && f.regularInvocableConst
  sizeNonConst := inner.nonConst.sized
  sizeConst := (inner.const.map (·.sized)).getD false
  reserveHintNonConst := inner.nonConst.approxSized
  reserveHintConst := (inner.const.map (·.approxSized)).getD false

/-- [range.adjacent.transform.view] `adjacent_transform_view<V, F, N>`: the
exposition-only members *`fun_`* (a *`movable-box`*`<F>`, modeled by the
function it holds, applied to the `N` references as a tuple) and *`inner_`*. -/
structure AdjacentTransformView (N : Nat) (β : Type) where
  /-- *`inner_`*. -/
  inner : AdjacentView N
  /-- *`fun_`*. -/
  fn : AdjElem inner.base_ N → β

/-- [range.adjacent.transform.view]/1 `explicit adjacent_transform_view(V
base, F fun)`: initializes *`fun_`* with `std::move(fun)` and *`inner_`*
with `std::move(base)`. -/
def AdjacentTransformView.ofBaseFun {N : Nat} {β : Type} (base : Range)
    (fn : AdjElem base N → β) : AdjacentTransformView N β := ⟨.ofBase base, fn⟩

/-- [range.adjacent.transform.view] `base()`: `return inner_.base();`. -/
def AdjacentTransformView.base {N : Nat} {β : Type} (v : AdjacentTransformView N β) : Range :=
  v.inner.base

/-- [range.adjacent.transform.view] `size()`: `return inner_.size();`. -/
def AdjacentTransformView.size {N : Nat} {β : Type} (v : AdjacentTransformView N β) : Nat :=
  v.inner.size

/-- [range.adjacent.transform.view] `reserve_hint()`:
`return inner_.reserve_hint();`. -/
def AdjacentTransformView.reserveHint {N : Nat} {β : Type} (v : AdjacentTransformView N β) : Nat :=
  v.inner.reserveHint

/-! ## [range.adjacent.transform.iterator] type level -/

/-- [range.adjacent.transform.iterator]/1 `iterator::iterator_category`
(always declared, since *`Base`* is a forward range): `input_iterator_tag`
if the invoke result is not a reference; otherwise determined by
`C = iterator_traits<iterator_t<Base>>::iterator_category`. -/
def adjacentTransformIteratorCategory (resultIsReference : Bool) (C : IterTag) : IterTag :=
  if !resultIsReference then .input
  else if C.derivedFrom .randomAccess then .randomAccess
  else if C.derivedFrom .bidirectional then .bidirectional
  else if C.derivedFrom .forward then .forward
  else .input

/-- [range.adjacent.transform.iterator] `iterator_concept =
inner-iterator<Const>::iterator_concept` (synopsis). -/
def adjacentTransformIteratorConcept (base : RangeTraits) : IterTag :=
  adjacentIteratorConcept base

/-- [range.adjacent.transform.iterator]/1 The rule coincides with the
single-view instance of the `zip_transform_view` rule
([range.zip.transform.iterator]/1). -/
theorem adjacentTransformIteratorCategory_eq_zip (r : Bool) (C : IterTag) :
    some (adjacentTransformIteratorCategory r C) = transformIteratorCategory true r [C] := by
  cases r <;> cases C <;> decide

/-- [range.adjacent.transform.iterator]/1 The category is never
`contiguous_iterator_tag`, and is `input_iterator_tag` for a non-reference
result. -/
theorem adjacentTransformIteratorCategory_props (r : Bool) (C : IterTag) :
    adjacentTransformIteratorCategory r C ≠ .contiguous ∧
      adjacentTransformIteratorCategory false C = .input := by
  cases r <;> cases C <;> decide

/-- [range.adjacent.transform.iterator] The *requires-clause* of each
member of `adjacent_transform_view::iterator<Const>` (synopsis), from the
traits of *`Base`* = *`maybe-const`*`<Const, V>` and
`convertible_to<inner-iterator<false>, inner-iterator<Const>>`.  The
members are those of `AdjIterMember` other than `iter_move`/`iter_swap`,
which this iterator does not declare. -/
def adjTransformIterMemberAvailable (c : Bool) (base : RangeTraits) (innerIterConvertible : Bool) :
    AdjIterMember → Bool
  | .convertingCtor => c && innerIterConvertible
  | .deref | .preInc | .postInc | .eq => true
  | .preDec | .postDec => base.isBidirectional
  | .plusAssign | .minusAssign | .subscript | .lt | .gt | .le | .ge | .plus | .plusRev | .minus =>
      base.isRandomAccess
  | .threeWay => base.isRandomAccess && base.iterThreeWay
  | .difference => base.iterSized
  | .iterMove | .iterSwap => false

/-- [range.adjacent.transform.iterator] Every member that
`adjacent_transform_view::iterator` declares forwards to the same-named
member of the inner `adjacent_view::iterator`, under the same constraint. -/
theorem adjTransformIterMemberAvailable_eq (c : Bool) (base : RangeTraits) (conv : Bool)
    (m : AdjIterMember) (h : m ≠ .iterMove ∧ m ≠ .iterSwap) :
    adjTransformIterMemberAvailable c base conv m = adjIterMemberAvailable c base conv m := by
  cases m <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2

/-- [range.adjacent.transform.iterator]/5 The exception specification of
`operator*`: `noexcept(invoke(*parent_->fun_,
*std::get<Is>(inner_.current_)...))` with `Is` = `0, 1, …, N - 1`. -/
def adjacentTransformDerefNoexcept (c : Bool) (f : CallableTraits) : Bool := f.nothrowInvoke c

/-- [range.adjacent.transform.iterator]/5 The pack `Is`: `0, 1, …, (N-1)`. -/
def adjacentTransformIs (N : Nat) : List Nat := List.range N

example : adjacentTransformIs 3 = [0, 1, 2] := by decide

/-! ## [range.adjacent.transform.iterator] value level -/

/-- [range.adjacent.transform.iterator] `adjacent_transform_view::iterator`:
the exposition-only members *`parent_`* (modeled by `*parent_->fun_`;
`none` is a null pointer) and *`inner_`*. -/
structure AdjTransformIter (V : Range) (N : Nat) (β : Type) where
  /-- *`parent_`*. -/
  parent : Option (AdjElem V N → β)
  /-- *`inner_`*. -/
  inner : AdjIter V N

namespace AdjTransformIter
variable {V : Range} {N : Nat} {β : Type}

/-- [range.adjacent.transform.iterator]/2 `iterator(Parent& parent,
inner-iterator<Const> inner)`: initializes *`parent_`* with
`addressof(parent)` and *`inner_`* with `std::move(inner)`. -/
def ofParent (fn : AdjElem V N → β) (inner : AdjIter V N) : AdjTransformIter V N β :=
  ⟨some fn, inner⟩

/-- [range.adjacent.transform.iterator]/3 `iterator(iterator<!Const> i)`:
initializes *`parent_`* with `i.parent_` and *`inner_`* with
`std::move(i.inner_)`. -/
def convert {W : Range} {γ : Type} (conv : V.Iter → W.Iter)
    (cfn : (AdjElem V N → β) → (AdjElem W N → γ)) (it : AdjTransformIter V N β) :
    AdjTransformIter W N γ := ⟨it.parent.map cfn, it.inner.convert conv⟩

/-- [range.adjacent.transform.iterator]/4 `operator*`:
`apply([&](const auto&... iters) -> decltype(auto) { return
invoke(*parent_->fun_, *iters...); }, inner_.current_)`. -/
def deref (st : V.Store) (it : AdjTransformIter V N β) : Option β :=
  match it.parent with
  | none => none
  | some f => (it.inner.deref st).map f

/-- [range.adjacent.transform.iterator]/6 `operator++()`:
`++inner_; return *this;`. -/
def inc (it : AdjTransformIter V N β) : AdjTransformIter V N β := { it with inner := it.inner.inc }

/-- [range.adjacent.transform.iterator]/7 `operator--()`:
`--inner_; return *this;`. -/
def dec (it : AdjTransformIter V N β) : AdjTransformIter V N β := { it with inner := it.inner.dec }

/-- [range.adjacent.transform.iterator]/8 `operator+=(x)`:
`inner_ += x; return *this;`. -/
def addAssign (it : AdjTransformIter V N β) (x : Int) : AdjTransformIter V N β :=
  { it with inner := it.inner.addAssign x }

/-- [range.adjacent.transform.iterator]/9 `operator-=(x)`:
`inner_ -= x; return *this;`. -/
def subAssign (it : AdjTransformIter V N β) (x : Int) : AdjTransformIter V N β :=
  { it with inner := it.inner.subAssign x }

/-- [range.adjacent.transform.iterator]/10 `operator[](n)`:
`apply([&](const auto&... iters) -> decltype(auto) { return
invoke(*parent_->fun_, iters[n]...); }, inner_.current_)`. -/
def index (st : V.Store) (it : AdjTransformIter V N β) (k : Int) : Option β :=
  match it.parent with
  | none => none
  | some f => (it.inner.index st k).map f

/-- [range.adjacent.transform.iterator]/11 The operators *op* that
paragraph 12 specifies together. -/
inductive RelOp where
  | eq | lt | gt | le | ge
  deriving Repr, DecidableEq

/-- [range.adjacent.transform.iterator]/11–12 `operator`*op*`(x, y)`:
`return x.inner_ op y.inner_;` for the Boolean-valued operators. -/
def rel [NeZero N] (op : RelOp) (x y : AdjTransformIter V N β) : Bool :=
  match op with
  | .eq => AdjIter.eq x.inner y.inner
  | .lt => AdjIter.lt x.inner y.inner
  | .gt => AdjIter.gt x.inner y.inner
  | .le => AdjIter.le x.inner y.inner
  | .ge => AdjIter.ge x.inner y.inner

/-- [range.adjacent.transform.iterator]/11–12 `operator<=>`:
`return x.inner_ <=> y.inner_;`. -/
def cmp [NeZero N] (x y : AdjTransformIter V N β) : Ordering := AdjIter.cmp x.inner y.inner

/-- [range.adjacent.transform.iterator]/13 `operator+(i, n)`:
`return iterator(*i.parent_, i.inner_ + n);`. -/
def plus (it : AdjTransformIter V N β) (k : Int) : AdjTransformIter V N β :=
  ⟨it.parent, it.inner.plus k⟩

/-- [range.adjacent.transform.iterator]/13 `operator+(n, i)`: same. -/
def plusRev (k : Int) (it : AdjTransformIter V N β) : AdjTransformIter V N β := it.plus k

/-- [range.adjacent.transform.iterator]/14 `operator-(i, n)`:
`return iterator(*i.parent_, i.inner_ - n);`. -/
def minus (it : AdjTransformIter V N β) (k : Int) : AdjTransformIter V N β :=
  ⟨it.parent, it.inner.minus k⟩

/-- [range.adjacent.transform.iterator]/15 `operator-(x, y)`:
`return x.inner_ - y.inner_;`. -/
def dist [NeZero N] (x y : AdjTransformIter V N β) : Int := AdjIter.dist x.inner y.inner

/-- [range.adjacent.transform.iterator]/4,10 `it[k]` is `*(it + k)`. -/
theorem index_eq_deref_plus (st : V.Store) (it : AdjTransformIter V N β) (k : Int) :
    it.index st k = (it.plus k).deref st := rfl

/-- [range.adjacent.transform.iterator]/4 Dereferencing applies the
function to the window the inner iterator refers to. -/
theorem deref_ofParent (st : V.Store) (fn : AdjElem V N → β) (inner : AdjIter V N) :
    (ofParent fn inner).deref st = (inner.deref st).map fn := rfl

/-- [range.adjacent.transform.iterator]/12 `x > y` is `y < x` and
`x >= y` is `y <= x`, as for the inner iterators. -/
theorem rel_swap [NeZero N] (x y : AdjTransformIter V N β) :
    rel .gt x y = rel .lt y x ∧ rel .ge x y = rel .le y x := ⟨rfl, rfl⟩

end AdjTransformIter

/-! ## [range.adjacent.transform.sentinel] -/

/-- [range.adjacent.transform.sentinel] The *requires-clause* of each
member of `adjacent_transform_view::sentinel<Const>`; `inner` describes
*`InnerView`*, whose `sentinelFor`/`sizedSentinelFor`/`sentConvertible`
relate *`inner-sentinel`* and *`inner-iterator`*. -/
def adjTransformSentMemberAvailable (c : Bool) (inner : ViewTraits) : AdjSentMember → Bool :=
  adjSentMemberAvailable c inner

/-- [range.adjacent.transform.sentinel]
`adjacent_transform_view::sentinel`: the exposition-only member
*`inner_`* (an *`inner-sentinel`*`<Const>`). -/
structure AdjTransformSent (V : Range) where
  /-- *`inner_`*. -/
  inner : AdjSent V

namespace AdjTransformSent
variable {V : Range} {N : Nat} [NeZero N] {β : Type}

/-- [range.adjacent.transform.sentinel]/1 `explicit
sentinel(inner-sentinel<Const> inner)`: initializes *`inner_`* with
`inner`. -/
def ofInner (inner : AdjSent V) : AdjTransformSent V := ⟨inner⟩

/-- [range.adjacent.transform.sentinel]/2 `sentinel(sentinel<!Const> i)`:
initializes *`inner_`* with `std::move(i.inner_)`. -/
def convert {W : Range} (conv : V.Sent → W.Sent) (s : AdjTransformSent V) : AdjTransformSent W :=
  ⟨s.inner.convert conv⟩

/-- [range.adjacent.transform.sentinel]/3 `operator==(x, y)`:
`return x.inner_ == y.inner_;`. -/
def eq (x : AdjTransformIter V N β) (y : AdjTransformSent V) : Bool := AdjSent.eq x.inner y.inner

/-- [range.adjacent.transform.sentinel]/4 `operator-(x, y)` (iterator minus
sentinel): `return x.inner_ - y.inner_;`. -/
def dist (x : AdjTransformIter V N β) (y : AdjTransformSent V) : Int := AdjSent.dist x.inner y.inner

/-- [range.adjacent.transform.sentinel]/4 `operator-(x, y)` (sentinel minus
iterator): `return x.inner_ - y.inner_;`. -/
def distRev (x : AdjTransformSent V) (y : AdjTransformIter V N β) : Int :=
  AdjSent.distRev x.inner y.inner

/-- [range.adjacent.transform.sentinel]/4 The two differences are opposite. -/
theorem distRev_add_dist (x : AdjTransformIter V N β) (y : AdjTransformSent V) :
    distRev y x + dist x y = 0 := AdjSent.distRev_add_dist x.inner y.inner

end AdjTransformSent

/-! ## [range.adjacent.transform.view] `begin`, `end`, traversal -/

/-- [range.adjacent.transform.view] The result of `end()`. -/
inductive AdjTransformEnd (V : Range) (N : Nat) (β : Type) where
  | sent (s : AdjTransformSent V)
  | iter (i : AdjTransformIter V N β)

namespace AdjacentTransformView
variable {N : Nat} {β : Type}

/-- [range.adjacent.transform.view] `begin()`:
`return iterator<Const>(*this, inner_.begin());`. -/
def begin (v : AdjacentTransformView N β) : AdjTransformIter v.inner.base_ N β :=
  .ofParent v.fn v.inner.begin

/-- [range.adjacent.transform.view] `end()`: `iterator<Const>(*this,
inner_.end())` if `common_range<InnerView>`, else
`sentinel<Const>(inner_.end())`. -/
def end_ (v : AdjacentTransformView N β) (bidi : Bool) (k : AdjacentEndKind) :
    Option (AdjTransformEnd v.inner.base_ N β) :=
  (v.inner.end_ bidi k).map fun
    | .sent s => .sent (.ofInner s)
    | .iter i => .iter (.ofParent v.fn i)

/-- [range.adjacent.transform.view] `it == end()`. -/
def atEnd [NeZero N] (v : AdjacentTransformView N β) (bidi : Bool) (k : AdjacentEndKind)
    (it : AdjTransformIter v.inner.base_ N β) : Bool :=
  match v.end_ bidi k with
  | some (.sent s) => AdjTransformSent.eq it s
  | some (.iter e) => AdjTransformIter.rel .eq it e
  | none => true

/-- [range.adjacent.transform.overview]/1 The sequence an
`adjacent_transform_view` produces ([stmt.ranged]). -/
def toList [NeZero N] (v : AdjacentTransformView N β) (bidi : Bool) (k : AdjacentEndKind)
    (fuel : Nat) : List β :=
  collect (v.atEnd bidi k) (AdjTransformIter.deref v.inner.base_.init) AdjTransformIter.inc fuel
    v.begin

/-- Traversal of an `adjacent_transform_view` starting from an arbitrary
inner iterator. -/
theorem collect_ofParent [NeZero N] (v : AdjacentTransformView N β) (bidi : Bool)
    (k : AdjacentEndKind) (fuel : Nat) (it : AdjIter v.inner.base_ N) :
    collect (v.atEnd bidi k) (AdjTransformIter.deref v.inner.base_.init) AdjTransformIter.inc fuel
        (.ofParent v.fn it) =
      (collect (v.inner.atEnd bidi k) (AdjIter.deref v.inner.base_.init) AdjIter.inc fuel it).map
        v.fn := by
  induction fuel generalizing it with
  | zero => rfl
  | succ m ih =>
    have hend : v.atEnd bidi k (.ofParent v.fn it) = v.inner.atEnd bidi k it := by
      unfold atEnd AdjacentView.atEnd end_
      cases h : v.inner.end_ bidi k with
      | none => rfl
      | some e => cases e <;> rfl
    simp only [collect, hend]
    split
    · rfl
    · rw [AdjTransformIter.deref_ofParent]
      cases h : AdjIter.deref v.inner.base_.init it with
      | none => simp
      | some e =>
        simp only [Option.map_some, List.map_cons]
        congr 1
        exact ih it.inc

/-- [range.adjacent.transform.overview]/1 The `M`-th element is the result
of applying the invocable object to the `M`-th through `(M+N-1)`-th
elements of the original view: the element sequence is the image under
*`fun_`* of the windows of the underlying `adjacent_view` (so it is empty
when that is, i.e. when the original view has fewer than `N` elements). -/
theorem toList_eq_map [NeZero N] (v : AdjacentTransformView N β) (bidi : Bool)
    (k : AdjacentEndKind) (fuel : Nat) :
    v.toList bidi k fuel = (v.inner.toList bidi k fuel).map v.fn :=
  collect_ofParent v bidi k fuel v.inner.begin

end AdjacentTransformView

/-! ## Examples -/

/-- [range.adjacent.transform.overview]/3 Example: `vector v = {1, 2, 3, 4}`
through `views::adjacent_transform<2>(std::multiplies())`. -/
def exAdjacentTransform : AdjacentTransformView 2 Nat :=
  .ofBaseFun (Range.ofList [1, 2, 3, 4]) fun t =>
    let a : Nat := t 0
    let b : Nat := t 1
    a * b

-- prints `2 6 12`.
#guard exAdjacentTransform.toList true .iterator 10 == [2, 6, 12]
#guard exAdjacentTransform.toList true .sentinel 10 == [2, 6, 12]
#guard exAdjacentTransform.size == 3
#guard exAdjacentTransform.begin.index exAdjacentTransform.inner.base_.init 2 == some 12
#guard AdjTransformIter.dist (exAdjacentTransform.begin.plus 2) exAdjacentTransform.begin == 2
#guard AdjTransformIter.rel .lt exAdjacentTransform.begin (exAdjacentTransform.begin.plus 1)
-- Fewer than `N` elements: empty.
#guard (AdjacentTransformView.ofBaseFun (N := 3) (Range.ofList [1, 2])
    (fun _ => (0 : Nat))).toList true .sentinel 10 == []

-- `multiplies()` returns a prvalue: `input_iterator_tag`, although the
-- concept is random access.
example : adjacentTransformIteratorCategory false vectorTraits.category = .input := by decide
example : adjacentTransformIteratorConcept vectorTraits = .randomAccess := by decide
example : adjacentTransformIteratorCategory true listTraits.category = .bidirectional := by decide
example : adjacentTransformViewConstraints (.simpleOf vectorTraits)
    { resultIsReference := fun _ => false } 2 = true := by decide

end CppStd.Ranges.Part06
