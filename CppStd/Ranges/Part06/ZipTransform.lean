import CppStd.Ranges.Part06.Zip

/-!
# [range.zip.transform] Zip transform view
-/

namespace CppStd.Ranges.Part06

/-! ## [range.zip.transform.overview] -/

/-- [range.zip.transform.overview]/2 The properties of
`FD = decay_t<decltype((F))>` consulted when `Es` is an empty pack. -/
structure NullaryCallableTraits (T : Type) where
  /-- `move_constructible<FD>`. -/
  moveConstructible : Bool
  /-- `regular_invocable<FD&>`. -/
  regularInvocable : Bool
  /-- `decay_t<invoke_result_t<FD&>>` (meaningful when invocable). -/
  decayedResult : T
  /-- Whether `decay_t<invoke_result_t<FD&>>` is an object type
  ([basic.types.general]). -/
  decayedResultIsObject : Bool

/-- [range.zip.transform.overview]/2 What `views::zip_transform(F, Es...)`
is expression-equivalent to. -/
inductive ZipTransformExpansion (E T : Type) where
  /-- The expression is ill-formed. -/
  | illFormed
  /-- `((void)F, auto(views::empty<decay_t<invoke_result_t<FD&>>>))`. -/
  | discardThenEmpty (f : E) (elem : T)
  /-- `zip_transform_view(F, Es...)` (class template argument deduction
  through the deduction guide of [range.zip.transform.view]). -/
  | zipTransformView (f : E) (es : List E)
  deriving Repr, DecidableEq

/-- [range.zip.transform.overview]/2 The customization point object
`views::zip_transform`. -/
def viewsZipTransform {E T : Type} (f : E) (fd : NullaryCallableTraits T) (es : List E) :
    ZipTransformExpansion E T :=
  if es.isEmpty then
    if !(fd.moveConstructible && fd.regularInvocable) || !fd.decayedResultIsObject then .illFormed
    else .discardThenEmpty f fd.decayedResult
  else .zipTransformView f es

/-- [range.zip.transform.overview]/2 Translation-time status of
`views::zip_transform(F, Es...)` as far as this paragraph decides it. -/
def viewsZipTransformConformance {E T : Type} (f : E) (fd : NullaryCallableTraits T)
    (es : List E) : Conformance :=
  match viewsZipTransform f fd es with
  | .illFormed => .illFormed
  | _ => .wellFormed

/-- [range.zip.transform.overview]/2 With an empty pack the expression is
well-formed iff `FD` is move constructible, regular-invocable as an lvalue
and its decayed result is an object type. -/
theorem viewsZipTransform_empty_wellFormed {E T : Type} (f : E) (fd : NullaryCallableTraits T) :
    viewsZipTransformConformance f fd [] = .wellFormed ↔
      (fd.moveConstructible = true ∧ fd.regularInvocable = true ∧
        fd.decayedResultIsObject = true) := by
  unfold viewsZipTransformConformance viewsZipTransform
  cases fd.moveConstructible <;> cases fd.regularInvocable <;>
    cases fd.decayedResultIsObject <;> simp

/-- [range.zip.transform.overview]/2 With a non-empty pack the paragraph
imposes no extra condition. -/
theorem viewsZipTransform_nonempty {E T : Type} (f e : E) (fd : NullaryCallableTraits T)
    (es : List E) : viewsZipTransform f fd (e :: es) = .zipTransformView f (e :: es) := rfl

example : viewsZipTransform "f" ⟨true, true, "int", true⟩ ([] : List String) =
    .discardThenEmpty "f" "int" := by decide
example : viewsZipTransform "f" ⟨true, true, "void", false⟩ ([] : List String) = .illFormed := by
  decide

/-! ## [range.zip.transform.view] -/

/-- [range.zip.transform.view] The compile-time properties of the callable
type `F` relative to the pack `Views...`. -/
structure CallableTraits where
  /-- `move_constructible<F>`. -/
  moveConstructible : Bool := true
  /-- `is_object_v<F>`. -/
  isObject : Bool := true
  /-- `regular_invocable<F&, range_reference_t<Views>...>`. -/
  regularInvocable : Bool := true
  /-- `regular_invocable<const F&, range_reference_t<const Views>...>`. -/
  regularInvocableConst : Bool := true
  /-- *`can-reference`*`<invoke_result_t<F&, range_reference_t<Views>...>>`. -/
  canReferenceResult : Bool := true
  /-- Whether `invoke_result_t<maybe-const<Const, F>&,
  range_reference_t<maybe-const<Const, Views>>...>` is a reference type,
  as a function of `Const`. -/
  resultIsReference : Bool → Bool
  /-- `noexcept(invoke(*parent_->fun_, *std::get<Is>(inner_.current_)...))`,
  as a function of `Const`. -/
  nothrowInvoke : Bool → Bool := fun _ => false

/-- [range.zip.transform.view] The constraints on the template arguments of
`zip_transform_view<F, Views...>`. -/
def zipTransformViewConstraints (f : CallableTraits) (vs : List ViewTraits) : Bool :=
  f.moveConstructible && zipViewConstraints vs && f.isObject && f.regularInvocable &&
    f.canReferenceResult

/-- [range.zip.transform.view] Which constrained members of
`zip_transform_view` participate. -/
structure ZipTransformViewMembers where
  /-- `begin()` (unconstrained). -/
  beginNonConst : Bool
  /-- `begin() const` : `requires range<const InnerView> &&
  regular_invocable<const F&, range_reference_t<const Views>...>`. -/
  beginConst : Bool
  /-- `end()` (unconstrained). -/
  endNonConst : Bool
  /-- `end() const` : same constraint as `begin() const`. -/
  endConst : Bool
  /-- `size()` : `requires sized_range<InnerView>`. -/
  sizeNonConst : Bool
  /-- `size() const` : `requires sized_range<const InnerView>`. -/
  sizeConst : Bool
  deriving Repr, DecidableEq

/-- [range.zip.transform.view] The requires-clauses of the synopsis, given
the traits `inner` of *`InnerView`* (`zip_view<Views...>`, see
`zipViewTraits`). -/
def zipTransformViewMembers (f : CallableTraits) (inner : ViewTraits) : ZipTransformViewMembers where
  beginNonConst := true
  beginConst := inner.const.isSome && f.regularInvocableConst
  endNonConst := true
  endConst := inner.const.isSome && f.regularInvocableConst
  sizeNonConst := inner.nonConst.sized
  sizeConst := match inner.const with
    | some r => r.sized
    | none => false

/-- [range.zip.transform.view] What `end()` returns: `iterator<Const>(*this,
zip_.end())` if `common_range<maybe-const<Const, InnerView>>`, otherwise
`sentinel<Const>(zip_.end())`. -/
inductive TransformEndKind where
  | iterator | sentinel
  deriving Repr, DecidableEq

/-- [range.zip.transform.view] Branch selection in `end()`. -/
def transformEndKind (inner : RangeTraits) : TransformEndKind :=
  if inner.common then .iterator else .sentinel

/-- [range.zip.transform.view] `zip_transform_view<F, Views...>`: the
exposition-only members *`fun_`* (a *`movable-box`*`<F>`, modeled by the
function it holds) and *`zip_`*.  `β` is the result of invoking `F`. -/
structure ZipTransformView (n : Nat) (β : Type) where
  /-- *`zip_`*. -/
  zip : ZipView n
  /-- *`fun_`*. -/
  fn : ZipElem zip.views → β

/-- [range.zip.transform.view]/1 `explicit zip_transform_view(F fun,
Views... views)`: initializes *`fun_`* with `std::move(fun)` and *`zip_`*
with `std::move(views)...`. -/
def ZipTransformView.ofFunViews {n : Nat} {β : Type} (views : Fin n → Range)
    (fn : ZipElem views → β) : ZipTransformView n β := ⟨.ofViews views, fn⟩

/-- [range.zip.transform.view] `size()`: `return zip_.size();`. -/
def ZipTransformView.size {n : Nat} {β : Type} (v : ZipTransformView n β) : Nat := v.zip.size

/-! ## [range.zip.transform.iterator] type level -/

/-- [range.zip.transform.iterator]/1 `iterator::iterator_category`: declared
iff *`Base`* models `forward_range`; then `input_iterator_tag` if the
invoke result is not a reference, otherwise the strongest of
random-access/bidirectional/forward that every category in `Cs` derives
from, else input. `cs` is the pack
`iterator_traits<iterator_t<maybe-const<Const, Views>>>::iterator_category...`. -/
def transformIteratorCategory (baseIsForward resultIsReference : Bool) (cs : List IterTag) :
    Option IterTag :=
  if !baseIsForward then none
  else if !resultIsReference then some .input
  else if cs.all (·.derivedFrom .randomAccess) then some .randomAccess
  else if cs.all (·.derivedFrom .bidirectional) then some .bidirectional
  else if cs.all (·.derivedFrom .forward) then some .forward
  else some .input

/-- [range.zip.transform.iterator]/1 `iterator_category` for
`zip_transform_view<F, Views...>::iterator<Const>`. -/
def zipTransformIteratorCategory (c : Bool) (f : CallableTraits) (vs : List ViewTraits) :
    Option IterTag :=
  match mcPack c vs with
  | none => none
  | some rs => transformIteratorCategory (zipIteratorConcept c vs |>.derivedFrom .forward)
      (f.resultIsReference c) (rs.map (·.category))

/-- [range.zip.transform.iterator] `iterator_concept =
ziperator<Const>::iterator_concept`. -/
def zipTransformIteratorConcept (c : Bool) (vs : List ViewTraits) : IterTag :=
  zipIteratorConcept c vs

/-- [range.zip.transform.iterator]/1 The category is never
`contiguous_iterator_tag`. -/
theorem transformIteratorCategory_ne_contiguous (b r : Bool) (cs : List IterTag) :
    transformIteratorCategory b r cs ≠ some .contiguous := by
  unfold transformIteratorCategory
  repeat' split
  all_goals simp

/-- [range.zip.transform.iterator]/1 When the invoke result is not a
reference, a declared category is `input_iterator_tag`. -/
theorem transformIteratorCategory_prvalue (cs : List IterTag) :
    transformIteratorCategory true false cs = some .input := rfl

/-- [range.zip.transform.iterator]/1 The category is declared iff *`Base`*
models `forward_range`. -/
theorem transformIteratorCategory_isSome (b r : Bool) (cs : List IterTag) :
    (transformIteratorCategory b r cs).isSome = b := by
  unfold transformIteratorCategory
  cases b <;> simp
  repeat' split
  all_goals simp

/-- [range.zip.transform.iterator] The constrained members of
`zip_transform_view::iterator<Const>` (synopsis). -/
inductive TransformIterMember where
  | convertingCtor | deref | preInc | postIncVoid | postIncIter | preDec | postDec
  | plusAssign | minusAssign | subscript | eq | threeWay
  | plus | plusRev | minus | difference
  deriving Repr, DecidableEq

/-- [range.zip.transform.iterator] The *requires-clause* of each member,
given the traits `base` of *`Base`* = *`maybe-const`*`<Const, InnerView>`
and whether `convertible_to<ziperator<false>, ziperator<Const>>`. -/
def zipTransformIterMemberAvailable (c : Bool) (base : RangeTraits) (innerIterConvertible : Bool) :
    TransformIterMember → Bool
  | .convertingCtor => c && innerIterConvertible
  | .deref | .preInc | .postIncVoid => true
  | .postIncIter => base.isForward
  | .preDec | .postDec => base.isBidirectional
  | .plusAssign | .minusAssign | .subscript | .threeWay | .plus | .plusRev | .minus =>
      base.isRandomAccess
  | .eq => base.iterEqComparable
  | .difference => base.iterSized

/-- [range.zip.transform.iterator]/5 The exception specification of
`operator*`: `noexcept(invoke(*parent_->fun_,
*std::get<Is>(inner_.current_)...))` with `Is` = `0, 1, …,
sizeof...(Views) - 1`. -/
def zipTransformDerefNoexcept (c : Bool) (f : CallableTraits) : Bool := f.nothrowInvoke c

/-! ## [range.zip.transform.iterator] value level -/

/-- [range.zip.transform.iterator] `zip_transform_view::iterator`: the
exposition-only members *`parent_`* and *`inner_`*.  The pointer
*`parent_`* is modeled by what is reached through it, `*parent_->fun_`;
`none` is the null pointer of a default-constructed iterator. -/
structure ZipTransformIter {n : Nat} (vs : Fin n → Range) (β : Type) where
  /-- *`parent_`*. -/
  parent : Option (ZipElem vs → β)
  /-- *`inner_`*. -/
  inner : ZipIter vs

namespace ZipTransformIter
variable {n : Nat} {vs : Fin n → Range} {β : Type}

/-- [range.zip.transform.iterator]/2 `iterator(Parent& parent,
ziperator<Const> inner)`: initializes *`parent_`* with `addressof(parent)`
and *`inner_`* with `std::move(inner)`. -/
def ofParent (fn : ZipElem vs → β) (inner : ZipIter vs) : ZipTransformIter vs β :=
  ⟨some fn, inner⟩

/-- [range.zip.transform.iterator]/3 `iterator(iterator<!Const> i)`:
initializes *`parent_`* with `i.parent_` and *`inner_`* with
`std::move(i.inner_)`; `conv` converts the constituent iterators, and
`cfn` is the same function object seen through the const view. -/
def convert {ws : Fin n → Range} {γ : Type}
    (conv : (i : Fin n) → (vs i).Iter → (ws i).Iter)
    (cfn : (ZipElem vs → β) → (ZipElem ws → γ)) (it : ZipTransformIter vs β) :
    ZipTransformIter ws γ := ⟨it.parent.map cfn, it.inner.convert conv⟩

/-- [range.zip.transform.iterator]/4 `operator*`:
`apply([&](const auto&... iters) -> decltype(auto) { return
invoke(*parent_->fun_, *iters...); }, inner_.current_)`. Not defined for a
null *`parent_`*. -/
def deref (st : ZipStore vs) (it : ZipTransformIter vs β) : Option β :=
  match it.parent with
  | none => none
  | some f => (it.inner.deref st).map f

/-- [range.zip.transform.iterator]/6 `operator++()`: `++inner_; return *this;`. -/
def inc (it : ZipTransformIter vs β) : ZipTransformIter vs β := { it with inner := it.inner.inc }

/-- [range.zip.transform.iterator]/7 `void operator++(int)`: `++*this`. -/
def postInc (it : ZipTransformIter vs β) : ZipTransformIter vs β := it.inc

/-- [range.zip.transform.iterator]/8 `operator--()`: `--inner_; return *this;`. -/
def dec (it : ZipTransformIter vs β) : ZipTransformIter vs β := { it with inner := it.inner.dec }

/-- [range.zip.transform.iterator]/9 `operator+=(x)`: `inner_ += x; return *this;`. -/
def addAssign (it : ZipTransformIter vs β) (x : Int) : ZipTransformIter vs β :=
  { it with inner := it.inner.addAssign x }

/-- [range.zip.transform.iterator]/10 `operator-=(x)`: `inner_ -= x; return *this;`. -/
def subAssign (it : ZipTransformIter vs β) (x : Int) : ZipTransformIter vs β :=
  { it with inner := it.inner.subAssign x }

/-- [range.zip.transform.iterator]/11 `operator[](n)`:
`invoke(*parent_->fun_, iters[iter_difference_t<Is>(n)]...)`. -/
def index (st : ZipStore vs) (it : ZipTransformIter vs β) (k : Int) : Option β :=
  match it.parent with
  | none => none
  | some f => (it.inner.index st k).map f

/-- [range.zip.transform.iterator]/12–13 `operator==`:
`return x.inner_ == y.inner_;`. -/
def eq (allBidi : Bool) (x y : ZipTransformIter vs β) : Bool := ZipIter.eq allBidi x.inner y.inner

/-- [range.zip.transform.iterator]/12–13 `operator<=>`:
`return x.inner_ <=> y.inner_;`. -/
def cmp (x y : ZipTransformIter vs β) : Ordering := ZipIter.cmp x.inner y.inner

/-- [range.zip.transform.iterator]/14 `operator+(i, n)`:
`return iterator(*i.parent_, i.inner_ + n);`. -/
def plus (it : ZipTransformIter vs β) (k : Int) : ZipTransformIter vs β :=
  ⟨it.parent, it.inner.plus k⟩

/-- [range.zip.transform.iterator]/14 `operator+(n, i)`: same. -/
def plusRev (k : Int) (it : ZipTransformIter vs β) : ZipTransformIter vs β := it.plus k

/-- [range.zip.transform.iterator]/15 `operator-(i, n)`:
`return iterator(*i.parent_, i.inner_ - n);`. -/
def minus (it : ZipTransformIter vs β) (k : Int) : ZipTransformIter vs β :=
  ⟨it.parent, it.inner.minus k⟩

/-- [range.zip.transform.iterator]/16 `operator-(x, y)`:
`return x.inner_ - y.inner_;`. -/
def dist (x y : ZipTransformIter vs β) : Int := ZipIter.dist x.inner y.inner

/-- [range.zip.transform.iterator]/4,11 `it[k]` is `*(it + k)`. -/
theorem index_eq_deref_plus (st : ZipStore vs) (it : ZipTransformIter vs β) (k : Int) :
    it.index st k = (it.plus k).deref st := rfl

/-- [range.zip.transform.iterator]/4 Dereferencing applies the function to
the tuple the underlying zip iterator refers to. -/
theorem deref_ofParent (st : ZipStore vs) (fn : ZipElem vs → β) (inner : ZipIter vs) :
    (ofParent fn inner).deref st = (inner.deref st).map fn := rfl

/-- [range.zip.transform.iterator]/9,14 `i + n` and `i += n` produce the
same iterator. -/
theorem plus_eq_addAssign (it : ZipTransformIter vs β) (k : Int) : it.plus k = it.addAssign k := rfl

end ZipTransformIter

/-! ## [range.zip.transform.sentinel] -/

/-- [range.zip.transform.sentinel] The *requires-clause* of each member of
`zip_transform_view::sentinel<Const>`, in terms of the pack `Views...`
(*`zentinel`*/*`ziperator`* are the sentinel/iterator of the inner
`zip_view`; `sentinel_for` between them holds iff the corresponding
`zip_view::sentinel` operator exists). -/
def zipTransformSentMemberAvailable (c : Bool) (vs : List ViewTraits) : ZipSentMember → Bool :=
  zipSentMemberAvailable c vs

/-- [range.zip.transform.sentinel] `zip_transform_view::sentinel`: the
exposition-only member *`inner_`* (a *`zentinel`*`<Const>`). -/
structure ZipTransformSent {n : Nat} (vs : Fin n → Range) where
  /-- *`inner_`*. -/
  inner : ZipSent vs

namespace ZipTransformSent
variable {n : Nat} {vs : Fin n → Range} {β : Type}

/-- [range.zip.transform.sentinel]/1 `explicit sentinel(zentinel<Const>
inner)`: initializes *`inner_`* with `inner`. -/
def ofInner (inner : ZipSent vs) : ZipTransformSent vs := ⟨inner⟩

/-- [range.zip.transform.sentinel]/2 `sentinel(sentinel<!Const> i)`:
initializes *`inner_`* with `std::move(i.inner_)`. -/
def convert {ws : Fin n → Range} (conv : (i : Fin n) → (vs i).Sent → (ws i).Sent)
    (s : ZipTransformSent vs) : ZipTransformSent ws := ⟨s.inner.convert conv⟩

/-- [range.zip.transform.sentinel]/3 `operator==(x, y)`:
`return x.inner_ == y.inner_;`. -/
def eq (x : ZipTransformIter vs β) (y : ZipTransformSent vs) : Bool := ZipSent.eq x.inner y.inner

/-- [range.zip.transform.sentinel]/4 `operator-(x, y)` (iterator minus
sentinel): `return x.inner_ - y.inner_;`. -/
def dist (x : ZipTransformIter vs β) (y : ZipTransformSent vs) : Int := ZipSent.dist x.inner y.inner

/-- [range.zip.transform.sentinel]/4 `operator-(x, y)` (sentinel minus
iterator): `return x.inner_ - y.inner_;`. -/
def distRev (x : ZipTransformSent vs) (y : ZipTransformIter vs β) : Int :=
  ZipSent.distRev x.inner y.inner

/-- [range.zip.transform.sentinel]/4 The two differences are opposite. -/
theorem distRev_add_dist (x : ZipTransformIter vs β) (y : ZipTransformSent vs) :
    distRev y x + dist x y = 0 := ZipSent.distRev_add_dist x.inner y.inner

end ZipTransformSent

/-! ## [range.zip.transform.view] `begin`, `end`, traversal -/

/-- [range.zip.transform.view] The result of `end()`. -/
inductive ZipTransformEnd {n : Nat} (vs : Fin n → Range) (β : Type) where
  | sent (s : ZipTransformSent vs)
  | iter (i : ZipTransformIter vs β)

namespace ZipTransformView
variable {n : Nat} {β : Type}

/-- [range.zip.transform.view] `begin()`:
`return iterator<Const>(*this, zip_.begin());`. -/
def begin (v : ZipTransformView n β) : ZipTransformIter v.zip.views β :=
  .ofParent v.fn v.zip.begin

/-- [range.zip.transform.view] `end()`: wraps `zip_.end()` (whose branch is
`k`) in an iterator if it is one (`common_range<InnerView>`), else in a
sentinel. -/
def end_ (v : ZipTransformView n β) (k : ZipEndKind) : Option (ZipTransformEnd v.zip.views β) :=
  (v.zip.end_ k).map fun
    | .sent s => .sent (.ofInner s)
    | .iter i => .iter (.ofParent v.fn i)

/-- [range.zip.transform.view] `it == end()`. -/
def atEnd (v : ZipTransformView n β) (k : ZipEndKind) (allBidi : Bool)
    (it : ZipTransformIter v.zip.views β) : Bool :=
  match v.end_ k with
  | some (.sent s) => ZipTransformSent.eq it s
  | some (.iter e) => ZipTransformIter.eq allBidi it e
  | none => true

/-- [range.zip.transform.overview]/1 The sequence a `zip_transform_view`
produces ([stmt.ranged]). -/
def toList (v : ZipTransformView n β) (k : ZipEndKind) (allBidi : Bool) (fuel : Nat) : List β :=
  collect (v.atEnd k allBidi) (ZipTransformIter.deref v.zip.initStore) ZipTransformIter.inc fuel
    v.begin

/-- Traversal of a `zip_transform_view` starting from an arbitrary inner
iterator. -/
theorem collect_ofParent (v : ZipTransformView n β) (k : ZipEndKind) (allBidi : Bool)
    (fuel : Nat) (it : ZipIter v.zip.views) :
    collect (v.atEnd k allBidi) (ZipTransformIter.deref v.zip.initStore) ZipTransformIter.inc fuel
        (.ofParent v.fn it) =
      (collect (v.zip.atEnd k allBidi) (ZipIter.deref v.zip.initStore) ZipIter.inc fuel it).map
        v.fn := by
  induction fuel generalizing it with
  | zero => rfl
  | succ m ih =>
    have hend : v.atEnd k allBidi (.ofParent v.fn it) = v.zip.atEnd k allBidi it := by
      unfold atEnd ZipView.atEnd end_
      cases h : v.zip.end_ k with
      | none => rfl
      | some e => cases e <;> rfl
    simp only [collect, hend]
    split
    · rfl
    · rw [ZipTransformIter.deref_ofParent]
      cases h : ZipIter.deref v.zip.initStore it with
      | none => simp
      | some e =>
        simp only [Option.map_some, List.map_cons]
        congr 1
        exact ih it.inc

/-- [range.zip.transform.overview]/1 The `M`-th element of a
`zip_transform_view` is the result of applying the invocable object to the
`M`-th elements of all views: its element sequence is the image under
*`fun_`* of the element sequence of the underlying `zip_view`. -/
theorem toList_eq_map (v : ZipTransformView n β) (k : ZipEndKind) (allBidi : Bool) (fuel : Nat) :
    v.toList k allBidi fuel = (v.zip.toList k allBidi fuel).map v.fn :=
  collect_ofParent v k allBidi fuel v.zip.begin

end ZipTransformView

/-! ## Examples -/

/-- [range.zip.transform.overview]/3 Example: `vector v1 = {1, 2}; vector v2
= {4, 5, 6};`. -/
def exZipTransformViews : Fin 2 → Range := fun i =>
  match i.val with
  | 0 => Range.ofList [1, 2]
  | _ => Range.ofList [4, 5, 6]

/-- [range.zip.transform.overview]/3 Example:
`views::zip_transform(plus(), v1, v2)`. -/
def exZipTransform : ZipTransformView 2 Nat :=
  .ofFunViews exZipTransformViews fun t =>
    let a : Nat := t 0
    let b : Nat := t 1
    a + b

-- [range.zip.transform.overview]/3 prints `5 7`.  Two vectors: `end()` is
-- `begin() + size()` and the transform view is common.
#guard exZipTransform.toList (zipEndKind [vectorTraits, vectorTraits]) true 10 == [5, 7]
#guard exZipTransform.size == 2
#guard exZipTransform.begin.index exZipTransform.zip.initStore 1 == some 7

example : transformEndKind
    ((zipRangeTraits [.simpleOf vectorTraits, .simpleOf vectorTraits] false).getD {}) = .iterator := by
  decide
-- `plus()` returns a prvalue, so `iterator_category` is `input_iterator_tag`
-- although `iterator_concept` is `random_access_iterator_tag`.
example : zipTransformIteratorCategory false { resultIsReference := fun _ => false }
    [.simpleOf vectorTraits, .simpleOf vectorTraits] = some .input := by decide
example : zipTransformIteratorConcept false [.simpleOf vectorTraits, .simpleOf vectorTraits] =
    .randomAccess := by decide
-- A callable returning a reference over a vector and a list: bidirectional.
example : zipTransformIteratorCategory false { resultIsReference := fun _ => true }
    [.simpleOf vectorTraits, .simpleOf listTraits] = some .bidirectional := by decide

end CppStd.Ranges.Part06
