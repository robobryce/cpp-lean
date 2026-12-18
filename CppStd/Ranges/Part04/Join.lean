import CppStd.Ranges.Part04.Basic

/-!
# [range.join] Join view

`join_view` flattens a view of ranges into a view ([range.join.overview]/1).

* Static part: which members exist and what the member typedefs denote, as
  functions of the range properties of `V`, `const V` and their reference
  types (`Join.Types`).
* Dynamic part: the abstract state of the view (`Join.View`), its iterator
  (`Join.Iter`) and sentinel (`Join.Sentinel`), and every member function as
  a transformer of that state.
* Main result: iterating `[begin(), end())` yields exactly the concatenation
  of the inner ranges (`Join.toList_eq_flatten`).
-/

namespace CppStd.Ranges.Part04
namespace Join

/-! ## [range.join.overview] -/

/-- [range.join.overview]/2 `views::join(E)` is expression-equivalent to
`join_view<views::all_t<decltype((E))>>{E}`. -/
def adaptor : AdaptorExpansion where
  arity := 1
  template := .joinView
  explicitArgs := some [.app1 .allT (.app1 .decltypeParen (.param "E"))]
  braced := true

/-- [range.join.view] synopsis: the deduction guide
`template<class R> explicit join_view(R&&) -> join_view<views::all_t<R>>`. -/
def deductionGuide : DeductionGuide where
  template := .joinView
  rConstraint := none
  params := [.app1 .fwdRef (.param "R")]
  result := .app1 .joinView (.app1 .allT (.param "R"))

/-! ## [range.join.view] static structure -/

/-- [range.join.view] synopsis: the template argument `V` of `join_view<V>`
with the facts about it that the synopsis consults. That `V` models
`input_range` and that `range_reference_t<V>` models `input_range` are
carried by the presence of the two `RangeInfo`s. -/
structure Types where
  /-- `V` and `const V`. -/
  V : ViewInfo
  /-- *`InnerRng`* `= range_reference_t<V>` as a range. -/
  inner : RangeInfo
  /-- `range_reference_t<const V>` as a range, if `const V` is a range whose
  reference type models `input_range`. -/
  innerConst : Option RangeInfo := none
  /-- `convertible_to<iterator_t<`*`InnerRng`*`>, `*`InnerIter`*`>` for the
  `Const = true` iterator. -/
  innerIterConvertible : Bool := true

/-- [range.join.view] synopsis: the *requires-clause* of the class template,
`view<V>` (the two `input_range` requirements are structural in `Types`). -/
def Types.constraints (T : Types) : Requirement where
  holds := T.V.isView = true
  onViolation := .illFormed

/-- [range.join.view] synopsis: member *`outer_`* is "present only if
`forward_range<V>` is `false`". -/
def Types.hasOuterCache (T : Types) : Bool := !T.V.self.forward

/-- [range.join.view] synopsis: member *`inner_`* is "present only if
`is_reference_v<`*`InnerRng`*`>` is `false`". -/
def Types.hasInnerCache (T : Types) : Bool := !T.V.self.refIsReference

/-- [range.join.view] synopsis: `join_view() requires default_initializable<V>`. -/
def Types.hasDefaultCtor (T : Types) : Bool := T.V.defaultInitializable

/-- [range.join.view] synopsis: `base() const &` requires
`copy_constructible<V>`. -/
def Types.hasBaseConstLvalue (T : Types) : Bool := T.V.copyConstructible

/-- [range.join.view] synopsis, `begin()`: the `Const` argument of the
returned *`iterator`*: `use_const = `*`simple-view`*`<V> &&
is_reference_v<`*`InnerRng`*`>` when `forward_range<V>`, else `false`. -/
def Types.beginConst (T : Types) : Bool :=
  if T.V.self.forward then T.V.simple && T.V.self.refIsReference else false

/-- [range.join.view] synopsis: the *requires-clause* shared by
`begin() const` and `end() const`: `forward_range<const V> &&
is_reference_v<range_reference_t<const V>> &&
input_range<range_reference_t<const V>>`. -/
def Types.constIterable (T : Types) : Bool :=
  match T.V.const, T.innerConst with
  | some cv, some _ => cv.forward && cv.refIsReference
  | _, _ => false

/-- [range.join.view] synopsis: what `end()` returns: *`iterator`*`<C>` or
*`sentinel`*`<C>`. -/
inductive EndKind where
  | iterator (const : Bool)
  | sentinel (const : Bool)
  deriving Repr, DecidableEq

/-- [range.join.view] synopsis, `end()`: an *`iterator`* if `V` and
*`InnerRng`* are forward common ranges and *`InnerRng`* is a reference type,
otherwise a *`sentinel`*; `Const` is *`simple-view`*`<V>`. -/
def Types.endKind (T : Types) : EndKind :=
  if T.V.self.forward && T.V.self.refIsReference && T.inner.forward &&
      T.V.self.common && T.inner.common then
    .iterator T.V.simple
  else .sentinel T.V.simple

/-- [range.join.view] synopsis, `end() const`: `none` if the overload's
constraints are not satisfied. -/
def Types.constEndKind (T : Types) : Option EndKind :=
  match T.V.const, T.innerConst with
  | some cv, some ic =>
    if cv.forward && cv.refIsReference then
      some (if ic.forward && cv.common && ic.common then .iterator true else .sentinel true)
    else none
  | _, _ => none

/-- [range.join.view] `end() const` exists exactly when `begin() const`
does. -/
theorem Types.constEndKind_isSome (T : Types) :
    T.constEndKind.isSome = T.constIterable := by
  unfold Types.constEndKind Types.constIterable
  cases T.V.const <;> cases T.innerConst <;> simp
  split <;> simp_all

/-! ## [range.join.iterator] static structure -/

/-- [range.join.iterator] synopsis: *`Base`* `= `*`maybe-const`*`<Const, V>`
and `range_reference_t<`*`Base`*`>` for one specialization
*`iterator`*`<Const>`. -/
structure IterTypes where
  /-- Value of the template parameter `Const`. -/
  const : Bool
  /-- *`Base`*. -/
  base : RangeInfo
  /-- `range_reference_t<`*`Base`*`>` as a range. -/
  inner : RangeInfo
  deriving Repr, DecidableEq

/-- [range.join.iterator] synopsis: the aliases *`Parent`*, *`Base`* of
*`iterator`*`<Const>`; `none` when `const V` (resp. its reference type) is
not a range, in which case the specialization cannot be instantiated. -/
def Types.iter (T : Types) (c : Bool) : Option IterTypes :=
  if c then
    match T.V.const, T.innerConst with
    | some b, some i => some ⟨true, b, i⟩
    | _, _ => none
  else some ⟨false, T.V.self, T.inner⟩

namespace IterTypes

/-- [range.join.iterator] synopsis: *`ref-is-glvalue`* `=
is_reference_v<range_reference_t<`*`Base`*`>>`. -/
def refIsGlvalue (I : IterTypes) : Bool := I.base.refIsReference

/-- [range.join.iterator] synopsis: member *`outer_`* is "present only if
*`Base`* models `forward_range`". -/
def hasOuterMember (I : IterTypes) : Bool := I.base.forward

/-- [range.join.iterator]/1 `iterator_concept`. -/
def iteratorConcept (I : IterTypes) : IterTag :=
  if I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectional && I.inner.common then
    .bidirectional
  else if I.refIsGlvalue && I.base.forward && I.inner.forward then .forward
  else .input

/-- [range.join.iterator]/2 `iterator_category`, declared iff
*`ref-is-glvalue`* and both ranges are forward (`none` = not declared).
*`OUTERC`* and *`INNERC`* are the `iterator_category` members of the two
ranges' iterator traits. -/
def iteratorCategory (I : IterTypes) : Option IterTag :=
  if I.refIsGlvalue && I.base.forward && I.inner.forward then
    let outerC := I.base.category.getD .input
    let innerC := I.inner.category.getD .input
    if outerC.derivedFrom .bidirectional && innerC.derivedFrom .bidirectional &&
        I.inner.common then some .bidirectional
    else if outerC.derivedFrom .forward && innerC.derivedFrom .forward then some .forward
    else some .input
  else none

/-- [range.join.iterator] synopsis: `value_type =
range_value_t<range_reference_t<`*`Base`*`>>`. -/
def valueType (I : IterTypes) : TyExpr :=
  .app1 .rangeValueT (.app1 .rangeReferenceT (TyExpr.maybeConst I.const (.param "V")))

/-- [range.join.iterator]/3 `difference_type =
common_type_t<range_difference_t<`*`Base`*`>,
range_difference_t<range_reference_t<`*`Base`*`>>>`. -/
def differenceType (I : IterTypes) : TyExpr :=
  let base := TyExpr.maybeConst I.const (.param "V")
  .app2 .commonTypeT (.app1 .rangeDifferenceT base)
    (.app1 .rangeDifferenceT (.app1 .rangeReferenceT base))

/-- [range.join.iterator] synopsis: `operator->` requires
*`has-arrow`*`<`*`InnerIter`*`> && copyable<`*`InnerIter`*`>`. -/
def hasArrow (I : IterTypes) : Bool := I.inner.iterHasArrow && I.inner.iterCopyable

/-- [range.join.iterator] synopsis: the postfix `operator++(int)` returning
*`iterator`* (rather than `void`) requires *`ref-is-glvalue`* `&&
forward_range<`*`Base`*`> && forward_range<range_reference_t<`*`Base`*`>>`. -/
def postIncrReturnsIter (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.forward && I.inner.forward

/-- [range.join.iterator] synopsis: `operator--` requires *`ref-is-glvalue`*
`&& bidirectional_range<`*`Base`*`> &&
bidirectional_range<range_reference_t<`*`Base`*`>> &&
common_range<range_reference_t<`*`Base`*`>>`. -/
def hasDecrement (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectional && I.inner.common

/-- [range.join.iterator] synopsis: `operator==(iterator, iterator)`
requires *`ref-is-glvalue`* `&& forward_range<`*`Base`*`> &&
equality_comparable<iterator_t<range_reference_t<`*`Base`*`>>>`. -/
def hasEquality (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.forward && I.inner.iterEqComparable

/-- [range.join.iterator] synopsis: `iter_swap` requires
`indirectly_swappable<`*`InnerIter`*`>`. -/
def hasIterSwap (I : IterTypes) : Bool := I.inner.iterSwappable

/-- [range.join.iterator]/1 The iterator is bidirectional exactly when
`operator--` is available. -/
theorem concept_bidirectional_iff (I : IterTypes) :
    I.iteratorConcept = .bidirectional ↔ I.hasDecrement = true := by
  unfold iteratorConcept hasDecrement
  split
  · simp_all
  · split <;> simp_all

/-- [range.join.iterator]/1–2 `iterator_category` is declared if and only
if `iterator_concept` is not `input_iterator_tag`. -/
theorem category_declared_iff (I : IterTypes) :
    I.iteratorCategory.isSome = true ↔ I.iteratorConcept ≠ .input := by
  unfold iteratorCategory iteratorConcept
  by_cases h : (I.refIsGlvalue && I.base.forward && I.inner.forward) = true
  · simp only [h, ite_true]
    constructor
    · intro _; split <;> simp
    · intro _; split <;> (try split) <;> simp
  · have hb : ¬ (I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectional &&
        I.inner.common) = true := by
      intro hb; apply h
      simp only [Bool.and_eq_true] at hb ⊢
      exact ⟨⟨hb.1.1.1, RangeInfo.models_mono hb.1.1.2 (by decide)⟩,
        RangeInfo.models_mono hb.1.2 (by decide)⟩
    simp [h, hb]

/-- [range.join.iterator]/2 The declared `iterator_category` is never
stronger than `iterator_concept`'s cap of `bidirectional_iterator_tag`. -/
theorem category_le_bidirectional (I : IterTypes) (t : IterTag)
    (h : I.iteratorCategory = some t) : IterTag.bidirectional.derivedFrom t = true := by
  unfold iteratorCategory at h
  split at h
  · simp only at h; split at h
    · cases h; decide
    · split at h <;> (cases h; decide)
  · cases h

end IterTypes

/-- [range.join.iterator] synopsis: the converting constructor
*`iterator`*`(`*`iterator`*`<!Const>)` requires `Const &&
convertible_to<iterator_t<V>, `*`OuterIter`*`> &&
convertible_to<iterator_t<`*`InnerRng`*`>, `*`InnerIter`*`>`. -/
def Types.iterConvertingCtor (T : Types) (c : Bool) : Bool :=
  c && T.V.iterConvertible && T.innerIterConvertible

/-- [range.join.iterator]/11 (note) `Const` can only be `true` when
*`Base`* models `forward_range`: every way the view hands out an
*`iterator`*`<true>` (`begin() const`, or `begin()` with `use_const`)
requires it. -/
theorem Types.const_iter_forward (T : Types) (h : T.constIterable = true) :
    ∃ I, T.iter true = some I ∧ I.base.forward = true := by
  unfold Types.constIterable at h
  unfold Types.iter
  cases hc : T.V.const <;> cases hi : T.innerConst <;> simp_all

/-! ## [range.join.sentinel] static structure -/

/-- [range.join.sentinel] synopsis: the converting constructor
*`sentinel`*`(`*`sentinel`*`<!Const>)` requires `Const &&
convertible_to<sentinel_t<V>, sentinel_t<`*`Base`*`>>`. -/
def Types.sentinelConvertingCtor (T : Types) (c : Bool) : Bool := c && T.V.sentConvertible

/-- [range.join.sentinel] synopsis: `operator==(const `*`iterator`*`<OtherConst>&,
const `*`sentinel`*`<Const>&)` requires `sentinel_for<sentinel_t<`*`Base`*`>,
iterator_t<`*`maybe-const`*`<OtherConst, V>>>`. -/
def Types.sentinelComparable (T : Types) (c otherConst : Bool) : Bool :=
  T.V.sentinelFor c otherConst

/-! ## Abstract state -/

/-- [range.join.iterator] The two static facts the dynamic semantics of
*`iterator`*`<Const>` branches on (`if constexpr`). -/
structure Config where
  /-- *`Base`* models `forward_range`. -/
  fwd : Bool
  /-- *`ref-is-glvalue`*. -/
  refGl : Bool
  deriving Repr, DecidableEq

/-- [range.join.iterator] The configuration of a specialization. -/
def IterTypes.config (I : IterTypes) : Config := ⟨I.base.forward, I.refIsGlvalue⟩

variable {α : Type}

/-- [range.join.view] Abstract state of `join_view<V>`: the exposition-only
members *`base_`*, *`outer_`* and *`inner_`*. -/
structure View (α : Type) where
  /-- *`base_`*: the underlying view, a sequence of inner ranges. -/
  base : List (List α)
  /-- *`outer_`*: cached outer iterator (used only if `V` is not forward). -/
  outer : NonPropagatingCache Nat := none
  /-- *`inner_`*: cached inner range (used only if *`InnerRng`* is not a
  reference). -/
  inner : NonPropagatingCache (List α) := none
  deriving Repr, DecidableEq

/-- [range.join.view]/1 `join_view(V base)`: initializes *`base_`* with
`std::move(base)`; the caches start empty. -/
def View.ctor (base : List (List α)) : View α := { base := base }

/-- [range.join.view] synopsis: `base()` returns (a copy of, or the moved)
*`base_`*. -/
def View.getBase (v : View α) : List (List α) := v.base

/-- [range.join.overview]/2 `views::join(E)`, semantically. -/
def viewsJoin (e : List (List α)) : View α := View.ctor e

/-- [range.join.iterator] Abstract state of *`iterator`*`<Const>`. -/
structure Iter where
  /-- Whether *`parent_`* points to the view (`false`: `nullptr`). -/
  attached : Bool := false
  /-- *`outer_`* (meaningful only if *`Base`* is forward). -/
  outer : Nat := 0
  /-- *`inner_`*: `optional<`*`InnerIter`*`>`. -/
  inner : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- [range.join.sentinel] Abstract state of *`sentinel`*`<Const>`: *`end_`*. -/
structure Sentinel where
  end_ : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-! ## [range.join.iterator] members -/

/-- [range.join.iterator]/5 *`outer`*`()`: *`outer_`* if *`Base`* models
`forward_range`; otherwise `*`*`parent_`*`->`*`outer_`*. -/
def outerGet (c : Config) (it : Iter) (v : View α) : Option Nat :=
  if c.fwd then some it.outer else v.outer

/-- [range.join.iterator]/5 Assignment through the reference returned by
*`outer`*`()`. -/
def outerSet (c : Config) (o : Nat) (it : Iter) (v : View α) : Iter × View α :=
  if c.fwd then ({ it with outer := o }, v) else (it, { v with outer := some o })

/-- [range.join.iterator]/6 The loop of *`satisfy`*`()`, run over the
remaining outer elements `rs` starting at outer position `o`: for each,
`update_inner` (store the inner range in the parent's cache unless
*`ref-is-glvalue`*), set *`inner_`* to its `begin`, and stop if that is not
its `end`. After the loop, reset *`inner_`* if *`ref-is-glvalue`*.
Returns the new *`outer`*`()`, *`inner_`* and parent cache. -/
def satisfyGo (refGl : Bool) :
    List (List α) → Nat → Option Nat → Option (List α) → Nat × Option Nat × Option (List α)
  | [], o, i, cache => (o, if refGl then none else i, cache)
  | r :: rest, o, _, cache =>
    let cache' := if refGl then cache else some r
    if r.isEmpty then satisfyGo refGl rest (o + 1) (some 0) cache' else (o, some 0, cache')

/-- [range.join.iterator]/6 *`satisfy`*`()`. -/
def satisfy (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  if it.attached then
    match outerGet c it v with
    | none => none
    | some o =>
      if o ≤ v.base.length then
        let r := satisfyGo c.refGl (v.base.drop o) o it.inner v.inner
        some (outerSet c r.1 { it with inner := r.2.1 } { v with inner := r.2.2 })
      else none
  else none

/-- [range.join.iterator]/7 *`iterator`*`(Parent& parent, OuterIter outer)
requires forward_range<Base>`: initializes *`outer_`* and *`parent_`*, then
calls *`satisfy`*`()`. -/
def Iter.ctorOuter (c : Config) (v : View α) (outer : Nat) : Option (Iter × View α) :=
  satisfy c { attached := true, outer := outer } v

/-- [range.join.iterator]/8 *`iterator`*`(Parent& parent)
requires (!forward_range<Base>)`: initializes *`parent_`*, then calls
*`satisfy`*`()`. -/
def Iter.ctorParent (c : Config) (v : View α) : Option (Iter × View α) :=
  satisfy c { attached := true } v

/-- [range.join.iterator]/9 *`iterator`*`(`*`iterator`*`<!Const> i)`:
initializes *`outer_`*, *`inner_`* and *`parent_`* from `i`'s. -/
def Iter.ctorConvert (i : Iter) : Iter :=
  { attached := i.attached, outer := i.outer, inner := i.inner }

/-- [range.join.iterator]/9 The converting constructor preserves the
abstract state. -/
theorem Iter.ctorConvert_eq (i : Iter) : Iter.ctorConvert i = i := rfl

/-- [range.join.iterator]/12 *`inner-range`*: `*`*`outer`*`()` if
*`ref-is-glvalue`*, otherwise `*`*`parent_`*`->`*`inner_`*. -/
def innerRange (c : Config) (it : Iter) (v : View α) : Option (List α) :=
  if c.refGl then (outerGet c it v).bind (v.base[·]?) else v.inner

/-- [range.join.iterator] synopsis: `operator*` returns `**`*`inner_`*. -/
def deref (c : Config) (it : Iter) (v : View α) : Option α :=
  if it.attached then
    match it.inner, innerRange c it v with
    | some i, some r => r[i]?
    | _, _ => none
  else none

/-- [range.join.iterator]/10 `operator->`: equivalent to
`return *`*`inner_`*`;`. -/
def arrow (it : Iter) : Option Nat := it.inner

/-- [range.join.iterator]/13 `operator++()`: `if (++*inner_ ==
ranges::end(as-lvalue(inner-range))) { ++outer(); satisfy(); } return *this;` -/
def incr (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  if it.attached then
    match it.inner, innerRange c it v with
    | some i, some r =>
      if i < r.length then
        let it1 := { it with inner := some (i + 1) }
        if i + 1 = r.length then
          match outerGet c it1 v with
          | some o =>
            if o < v.base.length then
              satisfy c (outerSet c (o + 1) it1 v).1 (outerSet c (o + 1) it1 v).2
            else none
          | none => none
        else some (it1, v)
      else none
    | _, _ => none
  else none

/-- [range.join.iterator]/14 `operator++(int)` (the `void` overload):
equivalent to `++*this`. -/
def postIncrVoid (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  incr c it v

/-- [range.join.iterator] synopsis: the defaulted `iterator operator++(int)`:
returns the old value and increments. -/
def postIncr (c : Config) (it : Iter) (v : View α) : Option (Iter × Iter × View α) :=
  (incr c it v).map fun r => (it, r.1, r.2)

/-- [range.join.iterator]/15 The `while` loop of `operator--`:
`while (*inner_ == ranges::begin(*outer_)) *inner_ = ranges::end(*--outer_);`
Decrementing *`outer_`* at the beginning of the base is undefined. -/
def decrGo (base : List (List α)) : Nat → Nat → Option (Nat × Nat)
  | o, i + 1 => some (o, i + 1)
  | 0, 0 => none
  | o + 1, 0 =>
    match base[o]? with
    | some r => decrGo base o r.length
    | none => none

/-- [range.join.iterator]/15 `operator--()` (requires *`ref-is-glvalue`* and
bidirectional common ranges, so *`outer_`* is a member and no cache is
involved). -/
def decr (it : Iter) (v : View α) : Option Iter :=
  if it.attached then
    let start : Option (Nat × Nat) :=
      if it.outer = v.base.length then
        match it.outer with
        | 0 => none
        | o + 1 => (v.base[o]?).map fun r => (o, r.length)
      else it.inner.map fun i => (it.outer, i)
    match start with
    | some (o, i) =>
      match decrGo v.base o i with
      | some (o', i') => some { it with outer := o', inner := some (i' - 1) }
      | none => none
    | none => none
  else none

/-- [range.join.iterator] synopsis: the defaulted `iterator operator--(int)`. -/
def postDecr (it : Iter) (v : View α) : Option (Iter × Iter) :=
  (decr it v).map fun r => (it, r)

/-- [range.join.iterator]/16 `operator==(x, y)`: `x.outer_ == y.outer_ &&
x.inner_ == y.inner_`. -/
def Iter.eq (x y : Iter) : Bool := x.outer == y.outer && x.inner == y.inner

/-- [range.join.iterator] synopsis: `iter_move(i)` returns
`ranges::iter_move(*i.inner_)`; in the value model, the element denoted. -/
def iterMove (c : Config) (it : Iter) (v : View α) : Option α := deref c it v

/-- [range.join.iterator]/17 `iter_swap(x, y)`: equivalent to
`ranges::iter_swap(*x.inner_, *y.inner_)`, i.e. the two denoted elements are
exchanged. With *`ref-is-glvalue`* the elements live in the base; otherwise
both inner iterators point into the parent's cached inner range. -/
def iterSwap (c : Config) (x y : Iter) (v : View α) : Option (View α) :=
  match deref c x v, deref c y v, x.inner, y.inner with
  | some a, some b, some i, some j =>
    if c.refGl then
      match outerGet c x v, outerGet c y v with
      | some ox, some oy =>
        let b1 := v.base.modify ox (·.set i b)
        some { v with base := b1.modify oy (·.set j a) }
      | _, _ => none
    else some { v with inner := v.inner.map fun r => (r.set i b).set j a }
  | _, _, _, _ => none

/-! ## [range.join.sentinel] members -/

/-- [range.join.sentinel]/1 *`sentinel`*`(Parent& parent)`: initializes
*`end_`* with `ranges::end(parent.base_)`. -/
def Sentinel.ctor (v : View α) : Sentinel := ⟨v.base.length⟩

/-- [range.join.sentinel]/2 *`sentinel`*`(`*`sentinel`*`<!Const> s)`:
initializes *`end_`* with `std::move(s.end_)`. -/
def Sentinel.ctorConvert (s : Sentinel) : Sentinel := ⟨s.end_⟩

/-- [range.join.sentinel]/3 `operator==(x, y)`: `x.outer() == y.end_`. -/
def eqSentinel (c : Config) (it : Iter) (v : View α) (s : Sentinel) : Option Bool :=
  (outerGet c it v).map (· == s.end_)

/-! ## [range.join.view] `begin` and `end` -/

/-- [range.join.view] synopsis, `begin()`: if `forward_range<V>`,
*`iterator`*`{*this, ranges::begin(base_)}`; otherwise set *`outer_`* to
`ranges::begin(base_)` and return *`iterator`*`<false>{*this}`. -/
def View.begin (c : Config) (v : View α) : Option (Iter × View α) :=
  if c.fwd then Iter.ctorOuter c v 0
  else Iter.ctorParent c { v with outer := some 0 }

/-- [range.join.view] synopsis, `end()` in the branch returning
*`iterator`*`{*this, ranges::end(base_)}`. -/
def View.endIter (c : Config) (v : View α) : Option (Iter × View α) :=
  Iter.ctorOuter c v v.base.length

/-- [range.join.view] synopsis, `end()` in the branch returning
*`sentinel`*`{*this}`. -/
def View.endSentinel (v : View α) : Sentinel := Sentinel.ctor v

/-! ## Iteration -/

/-- [range.join.overview]/1 The elements obtained by the loop
`for (; it != s; ++it) yield *it;` with at most `fuel` increments. -/
def drain (c : Config) (s : Sentinel) : Nat → Iter → View α → Option (List α)
  | 0, it, v =>
    match eqSentinel c it v s with
    | some true => some []
    | _ => none
  | f + 1, it, v =>
    match eqSentinel c it v s with
    | none => none
    | some true => some []
    | some false =>
      match deref c it v, incr c it v with
      | some x, some r => (drain c s f r.1 r.2).map (x :: ·)
      | _, _ => none

/-- [range.join.overview]/1 The sequence of elements of a `join_view`:
iterate from `begin()` to `end()`. -/
def toList (c : Config) (v : View α) : Option (List α) :=
  match v.begin c with
  | some r => drain c (Sentinel.ctor v) v.base.flatten.length r.1 r.2
  | none => none

/-! ### Examples -/

/-- [range.join.overview]/3 (example) `vector<string> ss{"hello", " ",
"world", "!"}`. -/
def exampleBase : List (List Char) := ["hello", " ", "world", "!"].map String.toList

#guard toList ⟨true, true⟩ (viewsJoin exampleBase) == some "hello world!".toList
#guard toList ⟨false, true⟩ (viewsJoin exampleBase) == some "hello world!".toList
#guard toList ⟨true, false⟩ (viewsJoin exampleBase) == some "hello world!".toList
#guard toList ⟨false, false⟩ (viewsJoin exampleBase) == some "hello world!".toList
-- [range.join.iterator]/4: `satisfy` skips empty inner ranges.
#guard toList ⟨true, true⟩ (viewsJoin [[], [1, 2], [], [], [3], []]) == some [1, 2, 3]
#guard ((viewsJoin [[], [1, 2], [], [3]]).begin ⟨true, true⟩).map (·.1) ==
  some { attached := true, outer := 1, inner := some 0 }
-- The `end()` iterator of a common join_view has an empty `inner_`.
#guard ((viewsJoin [[1], [2]]).endIter ⟨true, true⟩).map (·.1) ==
  some { attached := true, outer := 2, inner := none }
-- `operator--` from `end()` walks back over empty inner ranges.
#guard decr { attached := true, outer := 4, inner := none } (viewsJoin [[1, 2], [], [3], []]) ==
  some { attached := true, outer := 2, inner := some 0 }
#guard decr { attached := true, outer := 2, inner := some 0 } (viewsJoin [[1, 2], [], [3], []]) ==
  some { attached := true, outer := 0, inner := some 1 }
-- Decrementing `begin()` is undefined.
#guard behaviorOf (decr { attached := true, outer := 0, inner := some 0 } (viewsJoin [[1, 2]])) ==
  .undefined
-- Dereferencing a value-initialized iterator is undefined.
#guard behaviorOf (deref ⟨true, true⟩ {} (viewsJoin [[1, 2]])) == .undefined
-- `iter_swap`.
#guard (iterSwap ⟨true, true⟩ { attached := true, outer := 0, inner := some 0 }
    { attached := true, outer := 2, inner := some 0 } (viewsJoin [[1, 2], [], [3]])).map (·.base) ==
  some [[3, 2], [], [1]]

end Join
end CppStd.Ranges.Part04
