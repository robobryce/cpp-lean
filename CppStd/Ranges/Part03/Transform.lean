import CppStd.Ranges.Part03.Filter

/-!
# [range.transform]

`views::transform`, `transform_view`, `transform_view::iterator` and
`transform_view::sentinel`.
-/

namespace CppStd.Ranges.Part03

/-! ## [range.transform.view] -/

/-- [range.transform.view] (synopsis): the template is constrained by
`input_range<V>`, `move_constructible<F>`, `view<V>`, `is_object_v<F>`,
`regular_invocable<F&, range_reference_t<V>>` and
*can-reference*`<invoke_result_t<F&, range_reference_t<V>>>`. -/
def TransformView.templateConstraint
    (inputRange moveConstructibleF isView regularInvocable resultCanReference : Bool)
    (f : CppType) : Bool :=
  inputRange && moveConstructibleF && isView && f.isObjectType && regularInvocable &&
    resultCanReference

/-- [range.transform.view] (synopsis): the exposition-only members
`V base_ = V()` and *movable-box*`<F> fun_`. The function is given by its
(regular) result on each element. -/
structure TransformView (I S E F : Type) where
  /-- The exposition-only member `base_`. -/
  base_ : Rng I S E
  /-- The exposition-only member `fun_`. -/
  fun_ : MovableBox (E → F)

/-- [range.transform.iterator] (synopsis): *iterator*`<Const>`: the
exposition-only members `current_` and `parent_` (`none` is `nullptr`). -/
structure TransformView.Iterator (P I : Type) where
  /-- The exposition-only member `current_`. -/
  current : I
  /-- The exposition-only member `parent_`. -/
  parent : Option P := none
  deriving DecidableEq, Repr

/-- [range.transform.sentinel] (synopsis): *sentinel*`<Const>`: the
exposition-only member `end_`. -/
structure TransformView.Sentinel (S : Type) where
  /-- The exposition-only member `end_`. -/
  end_ : S
  deriving DecidableEq, Repr

namespace TransformView

variable {P I S E F : Type}

/-- [range.transform.view] (synopsis): the defaulted default constructor
requires `default_initializable<V> && default_initializable<F>`. -/
def defaultCtorUsable (vt : ViewType) (fDefaultInit : Bool) : Bool :=
  vt.defaultInit && fDefaultInit

/-- [range.transform.view]/1 *Effects*: `transform_view(V base, F fun)`
initializes `base_` with `std::move(base)` and `fun_` with
`std::move(fun)`. -/
def ctor (base : Rng I S E) (f : E → F) : TransformView I S E F := ⟨base, some f⟩

/-- [range.transform.view] (synopsis): `base() const &` (requires
`copy_constructible<V>`) returns `base_`; `base() &&` returns
`std::move(base_)`. -/
def base (v : TransformView I S E F) : Rng I S E := v.base_

/-- [range.transform.view] (synopsis): usability of the `base()` overloads
by value category of the object expression. -/
def baseUsable (vt : ViewType) (objCat : ValueCategory) : Bool :=
  if objCat = .lvalue then vt.copyConstructible else true

/-- [range.transform.view]/2–3 *Effects*: `begin()` is equivalent to
`return iterator<false>{*this, ranges::begin(base_)};` and `begin() const`
to `return iterator<true>{*this, ranges::begin(base_)};`. `self` is the
address of `*this`. -/
def begin (self : P) (v : TransformView I S E F) : Iterator P I := ⟨v.base_.begin, some self⟩

/-- [range.transform.view]/3, /6: the const overloads of `begin` and
(sentinel-returning) `end` require `range<const V> &&
regular_invocable<const F&, range_reference_t<const V>>`. -/
def hasConstBegin (vt : ViewType) (constInvocable : Bool) : Bool :=
  vt.const.isSome && constInvocable

/-- [range.transform.view]/4, /6 *Effects*: `end()` is equivalent to
`return sentinel<false>{ranges::end(base_)};` and the const overload to
`return sentinel<true>{ranges::end(base_)};`. -/
def endSentinel (v : TransformView I S E F) : Sentinel S := ⟨v.base_.end_⟩

/-- [range.transform.view]/5: the overload `iterator<false> end()` requires
`common_range<V>`; being more constrained it is then chosen over /4. -/
def endCommonRequires (vt : ViewType) : Bool := vt.nonConst.common

/-- [range.transform.view]/7: the overload `iterator<true> end() const`
requires `common_range<const V> &&
regular_invocable<const F&, range_reference_t<const V>>`. -/
def endConstCommonRequires (vt : ViewType) (constInvocable : Bool) : Bool :=
  match vt.const with
  | some c => c.common && constInvocable
  | none => false

/-- [range.transform.view]/5, /7 *Effects*: `end()` for a common underlying
range is equivalent to `return iterator<Const>{*this, ranges::end(base_)};`
(the sentinel type is the iterator type). -/
def endCommon (self : P) (v : TransformView I I E F) : Iterator P I := ⟨v.base_.end_, some self⟩

/-- [range.transform.view] (synopsis): `size()` requires `sized_range<V>`
(const overload: `sized_range<const V>`) and `reserve_hint()` requires
`approximately_sized_range<V>` (const: of `const V`). -/
def sizeRequires (c : Bool) (vt : ViewType) : Bool :=
  match vt.maybeConst c with
  | some b => b.sized
  | none => false

/-- [range.transform.view] (synopsis): see `sizeRequires`. -/
def reserveHintRequires (c : Bool) (vt : ViewType) : Bool :=
  match vt.maybeConst c with
  | some b => b.approxSized
  | none => false

/-- [range.transform.view] (synopsis): `size()` returns
`ranges::size(base_)`; `rangesSize` is `ranges::size` of the underlying
view. -/
def size (rangesSize : Rng I S E → Nat) (v : TransformView I S E F) : Nat := rangesSize v.base_

/-- [range.transform.view] (synopsis): `reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def reserveHint (rangesReserveHint : Rng I S E → Nat) (v : TransformView I S E F) : Nat :=
  rangesReserveHint v.base_

/-! ## [range.transform.iterator] -/

/-- [range.transform.iterator]/1: `iterator_concept` denotes
`random_access_iterator_tag` if *Base* models `random_access_range`;
otherwise `bidirectional_iterator_tag` if it models `bidirectional_range`;
otherwise `forward_iterator_tag` if it models `forward_range`; otherwise
`input_iterator_tag`. -/
def iteratorConcept (b : RangeType) : IterTag :=
  if b.models .randomAccess then .randomAccess
  else if b.models .bidirectional then .bidirectional
  else if b.models .forward then .forward
  else .input

/-- [range.transform.iterator]/2: `iterator_category` is declared iff *Base*
models `forward_range`. With `C` the base iterator's `iterator_category`:
if `is_reference_v<invoke_result_t<maybe-const<Const, F>&,
range_reference_t<Base>>>` (`resultIsReference`), it is
`random_access_iterator_tag` when `C` is derived from
`contiguous_iterator_tag` and `C` otherwise; if not, it is
`input_iterator_tag`. -/
def iteratorCategory (b : RangeType) (resultIsReference : Bool) : Option IterTag :=
  if b.models .forward then
    some (if resultIsReference then
            (if b.category.derivedFrom .contiguous then .randomAccess else b.category)
          else .input)
  else none

/-- [range.transform.iterator]/1: a transform iterator is never contiguous,
and its concept is the base's concept capped at random access. -/
theorem iteratorConcept_le (b : RangeType) :
    (iteratorConcept b).rank ≤ IterTag.randomAccess.rank ∧
    (iteratorConcept b).rank ≤ b.concept.rank := by
  unfold iteratorConcept RangeType.models
  cases b.concept <;> simp [IterTag.rank]

/-- [range.transform.iterator]/2: the declared category is never
`contiguous_iterator_tag`. -/
theorem iteratorCategory_ne_contiguous (b : RangeType) (r : Bool) :
    iteratorCategory b r ≠ some .contiguous := by
  unfold iteratorCategory
  cases hc : b.category <;> cases r <;> cases b.models .forward <;>
    simp [IterTag.derivedFrom, IterTag.rank]

/-- [range.transform.iterator] (synopsis): `value_type` is
`remove_cvref_t<invoke_result_t<maybe-const<Const, F>&,
range_reference_t<Base>>>`; `removeCvref` is [meta.trans.other]'s
transformation and `invokeResult` the invoke result type. -/
def Iterator.valueType (removeCvref : CppType → CppType) (invokeResult : CppType) : CppType :=
  removeCvref invokeResult

/-- [range.transform.iterator] (synopsis): the defaulted default constructor
requires `default_initializable<iterator_t<Base>>`. -/
def Iterator.defaultCtorUsable (b : RangeType) : Bool := b.iterDefaultInit

/-- [range.transform.iterator] (synopsis): default member initializers:
`current_ = iterator_t<Base>()`, `parent_ = nullptr`. -/
def Iterator.default (valueInit : I) : Iterator P I := { current := valueInit }

/-- [range.transform.iterator]/3 *Effects*: *iterator*`(Parent& parent,
iterator_t<Base> current)` initializes `current_` with `std::move(current)`
and `parent_` with `addressof(parent)`. -/
def Iterator.ctor (parent : P) (current : I) : Iterator P I := ⟨current, some parent⟩

/-- [range.transform.iterator]/4: the converting constructor requires
`Const && convertible_to<iterator_t<V>, iterator_t<Base>>`. -/
def Iterator.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.iterConvertibleToConst

/-- [range.transform.iterator]/4 *Effects*: *iterator*`(iterator<!Const> i)`
initializes `current_` with `std::move(i.current_)` and `parent_` with
`i.parent_`. -/
def Iterator.convert {I' : Type} (conv : I → I') (i : Iterator P I) : Iterator P I' :=
  ⟨conv i.current, i.parent⟩

/-- [range.transform.iterator]/5–6 *Effects*: `base() const &` is equivalent
to `return current_;` and `base() &&` to `return std::move(current_);`. -/
def Iterator.base (it : Iterator P I) : I := it.current

/-- `*parent_->fun_`: undefined if `parent_` is null ([expr.unary.op]) or
the box holds no value ([range.move.wrap]). `mem` gives the view at an
address. -/
def Iterator.parentFun (mem : P → TransformView I S E F) (it : Iterator P I) :
    Outcome (E → F) :=
  match it.parent with
  | none => .ub
  | some a =>
    match (mem a).fun_ with
    | some f => .ok f
    | none => .ub

/-- [range.transform.iterator] (synopsis): `operator*` returns
`invoke(*parent_->fun_, *current_)`. -/
def Iterator.deref (mem : P → TransformView I S E F) (ops : IterOps I S E)
    (it : Iterator P I) : Outcome F :=
  (Iterator.parentFun mem it).map fun f => f (ops.deref it.current)

/-- [range.transform.iterator]/7 *Effects*: `operator++` is equivalent to
`++current_; return *this;`. -/
def Iterator.inc (ops : IterOps I S E) (it : Iterator P I) : Iterator P I :=
  { it with current := ops.next it.current }

/-- [range.transform.iterator]/8 *Effects*: `void operator++(int)` is
equivalent to `++current_`. -/
def Iterator.postIncVoid (ops : IterOps I S E) (it : Iterator P I) : Iterator P I :=
  { it with current := ops.next it.current }

/-- [range.transform.iterator] (synopsis): `iterator operator++(int)`
requires `forward_range<Base>`. -/
def Iterator.postIncRequires (b : RangeType) : Bool := b.models .forward

/-- [range.transform.iterator] (synopsis): `iterator operator++(int)`
(defaulted): returns the old value and increments. Result: (returned copy,
new `*this`). -/
def Iterator.postInc (ops : IterOps I S E) (it : Iterator P I) : Iterator P I × Iterator P I :=
  (it, Iterator.inc ops it)

/-- [range.transform.iterator]/9: `operator--` requires
`bidirectional_range<Base>`. -/
def Iterator.decRequires (b : RangeType) : Bool := b.models .bidirectional

/-- [range.transform.iterator]/9 *Effects*: `operator--` is equivalent to
`--current_; return *this;`. -/
def Iterator.dec (ops : IterOps I S E) (it : Iterator P I) : Iterator P I :=
  { it with current := ops.prev it.current }

/-- [range.transform.iterator] (synopsis): `iterator operator--(int)`
(defaulted): returns the old value and decrements. -/
def Iterator.postDec (ops : IterOps I S E) (it : Iterator P I) : Iterator P I × Iterator P I :=
  (it, Iterator.dec ops it)

/-- [range.transform.iterator]/10–11, /13–19 and `operator[]`: these members
require `random_access_range<Base>`. -/
def Iterator.randomAccessRequires (b : RangeType) : Bool := b.models .randomAccess

/-- [range.transform.iterator]/10 *Effects*: `operator+=(n)` is equivalent
to `current_ += n; return *this;`. -/
def Iterator.addAssign (ops : IterOps I S E) (it : Iterator P I) (n : Int) : Iterator P I :=
  { it with current := ops.advance it.current n }

/-- [range.transform.iterator]/11 *Effects*: `operator-=(n)` is equivalent
to `current_ -= n; return *this;`. -/
def Iterator.subAssign (ops : IterOps I S E) (it : Iterator P I) (n : Int) : Iterator P I :=
  { it with current := ops.advance it.current (-n) }

/-- [range.transform.iterator] (synopsis): `operator[](n)` returns
`invoke(*parent_->fun_, current_[n])`, where `current_[n]` is
`*(current_ + n)` ([iterator.concept.random.access]). -/
def Iterator.index (mem : P → TransformView I S E F) (ops : IterOps I S E)
    (it : Iterator P I) (n : Int) : Outcome F :=
  (Iterator.parentFun mem it).map fun f => f (ops.deref (ops.advance it.current n))

/-- [range.transform.iterator]/12: `operator==` requires
`equality_comparable<iterator_t<Base>>`. -/
def Iterator.eqRequires (b : RangeType) : Bool := b.iterEqComparable

/-- [range.transform.iterator]/12 *Effects*: `operator==(x, y)` is
equivalent to `return x.current_ == y.current_;`. -/
def Iterator.eq (ops : IterOps I S E) (x y : Iterator P I) : Bool := ops.eq x.current y.current

/-- [range.transform.iterator]/13 *Effects*: `operator<(x, y)` is equivalent
to `return x.current_ < y.current_;`. -/
def Iterator.lt (ops : IterOps I S E) (x y : Iterator P I) : Bool := ops.lt x.current y.current

/-- [range.transform.iterator]/14 *Effects*: `operator>(x, y)` is equivalent
to `return y < x;`. -/
def Iterator.gt (ops : IterOps I S E) (x y : Iterator P I) : Bool := Iterator.lt ops y x

/-- [range.transform.iterator]/15 *Effects*: `operator<=(x, y)` is
equivalent to `return !(y < x);`. -/
def Iterator.le (ops : IterOps I S E) (x y : Iterator P I) : Bool := !Iterator.lt ops y x

/-- [range.transform.iterator]/16 *Effects*: `operator>=(x, y)` is
equivalent to `return !(x < y);`. -/
def Iterator.ge (ops : IterOps I S E) (x y : Iterator P I) : Bool := !Iterator.lt ops x y

/-- [range.transform.iterator]/17: `operator<=>` requires
`random_access_range<Base> && three_way_comparable<iterator_t<Base>>`. -/
def Iterator.threeWayRequires (b : RangeType) : Bool :=
  b.models .randomAccess && b.iterThreeWay

/-- [range.transform.iterator]/17 *Effects*: `operator<=>(x, y)` is
equivalent to `return x.current_ <=> y.current_;`. -/
def Iterator.cmp (ops : IterOps I S E) (x y : Iterator P I) : Ordering :=
  ops.cmp x.current y.current

/-- [range.transform.iterator]/18 *Effects*: `i + n` and `n + i` are
equivalent to `return iterator{*i.parent_, i.current_ + n};`.
Dereferencing a null `parent_` is undefined. -/
def Iterator.add (ops : IterOps I S E) (i : Iterator P I) (n : Int) : Outcome (Iterator P I) :=
  match i.parent with
  | some a => .ok (Iterator.ctor a (ops.advance i.current n))
  | none => .ub

/-- [range.transform.iterator]/19 *Effects*: `i - n` is equivalent to
`return iterator{*i.parent_, i.current_ - n};`. -/
def Iterator.sub (ops : IterOps I S E) (i : Iterator P I) (n : Int) : Outcome (Iterator P I) :=
  match i.parent with
  | some a => .ok (Iterator.ctor a (ops.advance i.current (-n)))
  | none => .ub

/-- [range.transform.iterator]/20: `x - y` requires
`sized_sentinel_for<iterator_t<Base>, iterator_t<Base>>`. -/
def Iterator.diffRequires (b : RangeType) : Bool := b.sizedIterator

/-- [range.transform.iterator]/20 *Effects*: `x - y` is equivalent to
`return x.current_ - y.current_;`. -/
def Iterator.diff (ops : IterOps I S E) (x y : Iterator P I) : Int := ops.diff x.current y.current

/-- [range.transform.iterator]/14–16: the derived comparisons are related to
`<` as usual: `x > y` iff `y < x`, `x <= y` iff not `x > y`, and
`x >= y` iff not `x < y`. -/
theorem Iterator.cmp_derived (ops : IterOps I S E) (x y : Iterator P I) :
    Iterator.gt ops x y = Iterator.lt ops y x ∧
    Iterator.le ops x y = !Iterator.gt ops x y ∧
    Iterator.ge ops x y = !Iterator.lt ops x y := ⟨rfl, rfl, rfl⟩

/-- [range.transform.iterator]/18: for an iterator with a parent, `i + n`
keeps the parent and has the same `current_` as `i += n`. -/
theorem Iterator.add_eq_addAssign (ops : IterOps I S E) (i : Iterator P I) (n : Int) (a : P)
    (h : i.parent = some a) : Iterator.add ops i n = .ok (Iterator.addAssign ops i n) := by
  cases i; simp_all [Iterator.add, Iterator.addAssign, Iterator.ctor]

/-! ## [range.transform.sentinel] -/

/-- [range.transform.sentinel]/1 *Effects*: *sentinel*`(sentinel_t<Base>
end)` initializes `end_` with `end`. -/
def Sentinel.ctor (e : S) : Sentinel S := ⟨e⟩

/-- [range.transform.sentinel]/2: the converting constructor requires
`Const && convertible_to<sentinel_t<V>, sentinel_t<Base>>`. -/
def Sentinel.convertRequires (c : Bool) (vt : ViewType) : Bool :=
  c && vt.sentConvertibleToConst

/-- [range.transform.sentinel]/2 *Effects*: *sentinel*`(sentinel<!Const> i)`
initializes `end_` with `std::move(i.end_)`. -/
def Sentinel.convert {S' : Type} (conv : S → S') (i : Sentinel S) : Sentinel S' := ⟨conv i.end_⟩

/-- [range.transform.sentinel]/3 *Effects*: `base()` is equivalent to
`return end_;`. -/
def Sentinel.base (s : Sentinel S) : S := s.end_

/-- [range.transform.sentinel]/4 *Effects*: `operator==(x, y)` is equivalent
to `return x.current_ == y.end_;` (requires `sentinel_for<sentinel_t<Base>,
iterator_t<maybe-const<OtherConst, V>>>`). -/
def Sentinel.eq (ops : IterOps I S E) (x : Iterator P I) (y : Sentinel S) : Bool :=
  ops.eqSent x.current y.end_

/-- [range.transform.sentinel]/5–6: both `operator-` overloads require
`sized_sentinel_for<sentinel_t<Base>, iterator_t<maybe-const<OtherConst,
V>>>`. -/
def Sentinel.diffRequires (b : RangeType) : Bool := b.sizedSentinel

/-- [range.transform.sentinel]/5 *Effects*: `x - y` (iterator minus
sentinel) is equivalent to `return x.current_ - y.end_;`; `iterMinusSent` is
`i - s` on the underlying types ([iterator.concept.sizedsentinel]). -/
def Sentinel.iterMinus (iterMinusSent : I → S → Int) (x : Iterator P I) (y : Sentinel S) : Int :=
  iterMinusSent x.current y.end_

/-- [range.transform.sentinel]/6 *Effects*: `y - x` (sentinel minus
iterator) is equivalent to `return y.end_ - x.current_;`. -/
def Sentinel.minusIter (ops : IterOps I S E) (y : Sentinel S) (x : Iterator P I) : Int :=
  ops.sentDiff y.end_ x.current

/-- [range.transform.view]/4, [range.transform.sentinel]/1: `end()` is the
sentinel constructed from `ranges::end(base_)`. -/
theorem endSentinel_eq_ctor (v : TransformView I S E F) :
    endSentinel v = Sentinel.ctor v.base_.end_ := rfl

/-! ## The sequence a `transform_view` denotes -/

/-- The range a `transform_view` with function `f` presents, as given by its
members: `begin()` is `ranges::begin(base_)` ([range.transform.view]/2),
`++` etc. act on `current_` ([range.transform.iterator]/7–20), `*` is
`invoke(fun, *current_)` and the end is `ranges::end(base_)`
([range.transform.view]/4, [range.transform.sentinel]/4). -/
def rng (b : Rng I S E) (f : E → F) : Rng I S F :=
  { deref := fun i => f (b.deref i)
    next := b.next, prev := b.prev, advance := b.advance, diff := b.diff
    sentDiff := b.sentDiff, eq := b.eq, lt := b.lt, cmp := b.cmp, eqSent := b.eqSent
    begin := b.begin, end_ := b.end_ }

/-- [range.transform.overview]: The transformed range is finite when the underlying one is. -/
def rngFinite (b : Rng I S E) (fin : b.Finite) (f : E → F) : (rng b f).Finite :=
  ⟨fin.dist, fin.step⟩

/-- [range.transform.overview]: `rng` agrees with the member specifications. -/
theorem rng_agrees (self : P) (v : TransformView I S E F) (f : E → F) (hf : v.fun_ = some f)
    (it : Iterator P I) (hpar : it.parent = some self) :
    (begin self v).current = (rng v.base_ f).begin ∧
    (Iterator.inc v.base_.toIterOps it).current = (rng v.base_ f).next it.current ∧
    Iterator.deref (fun _ => v) v.base_.toIterOps it = .ok ((rng v.base_ f).deref it.current) ∧
    Sentinel.eq v.base_.toIterOps it (endSentinel v) =
      (rng v.base_ f).eqSent it.current (rng v.base_ f).end_ := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [Iterator.deref, Iterator.parentFun, hpar, hf, rng, Except.map]

/-- [range.transform.overview]: Traversal of the transformed range from `i` maps the underlying
traversal. -/
theorem listFrom_rng (b : Rng I S E) (fin : b.Finite) (f : E → F) (i : I) :
    (rng b f).listFrom (rngFinite b fin f) i = (b.listFrom fin i).map f := by
  induction hn : fin.dist i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    subst hn
    by_cases h : b.eqSent i b.end_ = true
    · have h' : (rng b f).eqSent i (rng b f).end_ = true := h
      rw [Rng.listFrom_end _ _ _ h', Rng.listFrom_end _ _ _ h]; rfl
    · have h' : ¬ (rng b f).eqSent i (rng b f).end_ = true := h
      rw [Rng.listFrom_cons _ _ _ h', Rng.listFrom_cons _ _ _ h, List.map_cons]
      show f (b.deref i) :: (rng b f).listFrom (rngFinite b fin f) (b.next i) = _
      rw [ih _ (fin.step i (by simpa using h)) _ rfl]

/-- [range.transform.overview]/1: `transform_view` presents a view of an
underlying sequence after applying a transformation function to each
element. -/
theorem toList_rng (b : Rng I S E) (fin : b.Finite) (f : E → F) :
    (rng b f).toList (rngFinite b fin f) = (b.toList fin).map f :=
  listFrom_rng b fin f b.begin

/-- [range.transform.view] (synopsis): `size()` is the size of the base;
correspondingly the view has as many elements as the base. -/
theorem length_rng (b : Rng I S E) (fin : b.Finite) (f : E → F) :
    ((rng b f).toList (rngFinite b fin f)).length = (b.toList fin).length := by
  rw [toList_rng, List.length_map]

/-- [range.transform.overview]/3 (example): transforming `{0, 1, 2, 3, 4}`
with `i * i` prints `0 1 4 9 16`. -/
def exampleSquares : List Nat :=
  (rng (Rng.ofList [0, 1, 2, 3, 4]) (fun i => i * i)).toList
    (rngFinite _ (Rng.ofListFinite _) _)

#guard exampleSquares = [0, 1, 4, 9, 16]

/-- [range.transform.overview]/2–3: `views::transform(E, F)` is
`transform_view(E, F)`; the example again through the members (`begin`,
`operator[]`, sentinel `-`). -/
def exampleSquaresView : TransformView Nat Nat Nat Nat :=
  adaptorCall (fun (l : List Nat) => Rng.ofList l) ctor [0, 1, 2, 3, 4] (fun i => i * i)

#guard (Iterator.index (fun _ : Unit => exampleSquaresView) exampleSquaresView.base_.toIterOps
  (begin () exampleSquaresView) 3).toOption = some 9
#guard Sentinel.minusIter exampleSquaresView.base_.toIterOps (endSentinel exampleSquaresView)
  (begin () exampleSquaresView) = 5
#guard (Iterator.deref (fun _ : Unit => exampleSquaresView) exampleSquaresView.base_.toIterOps
  (Iterator.default 2 : Iterator Unit Nat)).toOption = none

end TransformView

end CppStd.Ranges.Part03
