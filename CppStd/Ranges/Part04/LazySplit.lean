import CppStd.Ranges.Part04.Basic

/-!
# [range.lazy.split] Lazy split view

`lazy_split_view` takes a view and a delimiter and splits the view into
subranges on the delimiter ([range.lazy.split.overview]/1). Its outer
iterator walks the subranges, the inner iterator the elements of one
subrange; when `V` is only an input range both share the single position
*`current_`* stored in the view.
-/

namespace CppStd.Ranges.Part04
namespace LazySplit

/-! ## [range.lazy.split.overview] -/

/-- [range.lazy.split.overview]/2 `views::lazy_split(E, F)` is
expression-equivalent to `lazy_split_view(E, F)`. -/
def adaptor : AdaptorExpansion where
  arity := 2
  template := .lazySplitView
  explicitArgs := none
  braced := false

/-- [range.lazy.split.view] synopsis: the first deduction guide
`template<class R, class P> lazy_split_view(R&&, P&&)
-> lazy_split_view<views::all_t<R>, views::all_t<P>>`. -/
def deductionGuideRange : DeductionGuide where
  template := .lazySplitView
  rConstraint := none
  params := [.app1 .fwdRef (.param "R"), .app1 .fwdRef (.param "P")]
  result := .app2 .lazySplitView (.app1 .allT (.param "R")) (.app1 .allT (.param "P"))

/-- [range.lazy.split.view] synopsis: the second deduction guide
`template<input_range R> lazy_split_view(R&&, range_value_t<R>)
-> lazy_split_view<views::all_t<R>, single_view<range_value_t<R>>>`. -/
def deductionGuideElement : DeductionGuide where
  template := .lazySplitView
  rConstraint := some .input
  params := [.app1 .fwdRef (.param "R"), .app1 .rangeValueT (.param "R")]
  result := .app2 .lazySplitView (.app1 .allT (.param "R"))
    (.app1 .singleView (.app1 .rangeValueT (.param "R")))

/-! ## [range.lazy.split.view] static structure -/

/-- [range.lazy.split.view] synopsis: what the exposition-only concept
*`tiny-range`* inspects of a type `R`. -/
structure TinyInfo where
  /-- `sized_range<R>`. -/
  sized : Bool
  /-- The value of `remove_reference_t<R>::size()` if that is a well-formed
  constant expression usable as a template argument
  (`typename `*`require-constant`*`<remove_reference_t<R>::size()>`),
  otherwise `none`. -/
  staticSize : Option Nat
  deriving Repr, DecidableEq

/-- [range.lazy.split.view] synopsis: *`tiny-range`*`<R>` =
`sized_range<R> && requires { typename
`*`require-constant`*`<remove_reference_t<R>::size()>; } &&
(remove_reference_t<R>::size() <= 1)`. -/
def TinyInfo.tinyRange (t : TinyInfo) : Bool :=
  t.sized && match t.staticSize with
    | some n => n ≤ 1
    | none => false

/-- [range.lazy.split.view] A *`tiny-range`* has a statically known size of
0 or 1. -/
theorem TinyInfo.tinyRange_iff (t : TinyInfo) :
    t.tinyRange = true ↔ t.sized = true ∧ (t.staticSize = some 0 ∨ t.staticSize = some 1) := by
  unfold TinyInfo.tinyRange
  cases h : t.staticSize with
  | none => simp
  | some n =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq]
    constructor
    · rintro ⟨hs, hn⟩; exact ⟨hs, by omega⟩
    · rintro ⟨hs, hn⟩; exact ⟨hs, by omega⟩

/-- [range.lazy.split.view] synopsis: the template arguments `V` and
`Pattern` of `lazy_split_view<V, Pattern>` with the facts the synopsis
consults. `input_range<V>` is carried by the presence of `V.self`. -/
structure Types where
  /-- `V` and `const V`. -/
  V : ViewInfo
  /-- `Pattern` and `const Pattern`. -/
  pattern : ViewInfo
  /-- The *`tiny-range`* data of `Pattern`. -/
  patternTiny : TinyInfo
  /-- `indirectly_comparable<iterator_t<V>, iterator_t<Pattern>,
  ranges::equal_to>` ([alg.req.ind.cmp]). -/
  indirectlyComparable : Bool := true
  /-- `constructible_from<V, views::all_t<R>>` for the argument type `R` of
  the element constructor. -/
  vConstructibleFromAll : Bool := true
  /-- `constructible_from<Pattern, single_view<range_value_t<R>>>`. -/
  patternConstructibleFromSingle : Bool := false

/-- [range.lazy.split.view] synopsis: the constraints of the class
template: `forward_range<Pattern>`, `view<V>`, `view<Pattern>`,
`indirectly_comparable<iterator_t<V>, iterator_t<Pattern>, ranges::equal_to>`
and `forward_range<V> || `*`tiny-range`*`<Pattern>`. -/
def Types.constraints (T : Types) : Requirement where
  holds := T.pattern.self.forward = true ∧ T.V.isView = true ∧ T.pattern.isView = true ∧
    T.indirectlyComparable = true ∧ (T.V.self.forward || T.patternTiny.tinyRange) = true
  onViolation := .illFormed

/-- [range.lazy.split.view] synopsis: member *`current_`* of the view is
"present only if `forward_range<V>` is `false`". -/
def Types.hasCurrentCache (T : Types) : Bool := !T.V.self.forward

/-- [range.lazy.split.view] synopsis: `lazy_split_view() requires
default_initializable<V> && default_initializable<Pattern>`. -/
def Types.hasDefaultCtor (T : Types) : Bool :=
  T.V.defaultInitializable && T.pattern.defaultInitializable

/-- [range.lazy.split.view] synopsis: the constructor
`lazy_split_view(R&& r, range_value_t<R> e)` requires
`constructible_from<V, views::all_t<R>> &&
constructible_from<Pattern, single_view<range_value_t<R>>>`. -/
def Types.hasElementCtor (T : Types) : Bool :=
  T.vConstructibleFromAll && T.patternConstructibleFromSingle

/-- [range.lazy.split.view] synopsis: `base() const &` requires
`copy_constructible<V>`. -/
def Types.hasBaseConstLvalue (T : Types) : Bool := T.V.copyConstructible

/-- [range.lazy.split.view] synopsis, `begin()`: the `Const` argument of
the returned *`outer-iterator`*: *`simple-view`*`<V> &&
`*`simple-view`*`<Pattern>` if `forward_range<V>`, else `false`. -/
def Types.beginConst (T : Types) : Bool :=
  if T.V.self.forward then T.V.simple && T.pattern.simple else false

/-- [range.lazy.split.view] synopsis: `begin() const requires
forward_range<V> && forward_range<const V> && forward_range<const Pattern>`. -/
def Types.hasConstBegin (T : Types) : Bool :=
  T.V.self.forward &&
    (match T.V.const with | some cv => cv.forward | none => false) &&
    (match T.pattern.const with | some cp => cp.forward | none => false)

/-- [range.lazy.split.view] synopsis: `end() requires forward_range<V> &&
common_range<V>`; when present it returns
*`outer-iterator`*`<`*`simple-view`*`<V> && `*`simple-view`*`<Pattern>>`
(the result is the `Const` argument). -/
def Types.endConst (T : Types) : Option Bool :=
  if T.V.self.forward && T.V.self.common then some (T.V.simple && T.pattern.simple) else none

/-- [range.lazy.split.view] synopsis: what `end() const` returns. -/
inductive ConstEndKind where
  /-- *`outer-iterator`*`<true>{*this, ranges::end(base_)}`. -/
  | iterator
  /-- `default_sentinel`. -/
  | defaultSentinel
  deriving Repr, DecidableEq

/-- [range.lazy.split.view] synopsis, `end() const` (unconstrained): an
*`outer-iterator`*`<true>` if `forward_range<V> && forward_range<const V> &&
common_range<const V> && forward_range<const Pattern>`, otherwise
`default_sentinel`. -/
def Types.constEndKind (T : Types) : ConstEndKind :=
  if T.hasConstBegin && (match T.V.const with | some cv => cv.common | none => false) then
    .iterator
  else .defaultSentinel

/-- [range.lazy.split.view] `end() const` returns an iterator only when
`begin() const` exists. -/
theorem Types.constEnd_iterator_hasConstBegin (T : Types)
    (h : T.constEndKind = .iterator) : T.hasConstBegin = true := by
  unfold Types.constEndKind at h
  by_cases hb : T.hasConstBegin = true
  · exact hb
  · simp [hb] at h

/-! ## [range.lazy.split.outer], [range.lazy.split.inner] static structure -/

/-- [range.lazy.split.outer] synopsis: *`Base`* `=
`*`maybe-const`*`<Const, V>` for one specialization
*`outer-iterator`*`<Const>` / *`inner-iterator`*`<Const>`. -/
structure IterTypes where
  /-- Value of the template parameter `Const`. -/
  const : Bool
  /-- *`Base`*. -/
  base : RangeInfo
  deriving Repr, DecidableEq

/-- [range.lazy.split.outer] synopsis: the alias *`Base`*; `none` when
`const V` is not a range. -/
def Types.iter (T : Types) (c : Bool) : Option IterTypes :=
  (T.V.maybeConst c).map fun b => ⟨c, b⟩

namespace IterTypes

/-- [range.lazy.split.outer] synopsis: `iterator_concept =
conditional_t<forward_range<`*`Base`*`>, forward_iterator_tag,
input_iterator_tag>`. -/
def outerConcept (I : IterTypes) : IterTag := if I.base.forward then .forward else .input

/-- [range.lazy.split.outer] synopsis: `iterator_category =
input_iterator_tag`, "present only if *`Base`* models `forward_range`". -/
def outerCategory (I : IterTypes) : Option IterTag :=
  if I.base.forward then some .input else none

/-- [range.lazy.split.outer] synopsis: `difference_type =
range_difference_t<`*`Base`*`>` (also the `difference_type` of
*`inner-iterator`*, [range.lazy.split.inner] synopsis). -/
def differenceType (I : IterTypes) : TyExpr :=
  .app1 .rangeDifferenceT (TyExpr.maybeConst I.const (.param "V"))

/-- [range.lazy.split.outer] synopsis: the postfix `operator++(int)`
returning *`outer-iterator`* (rather than `void`) requires
`forward_range<`*`Base`*`>`; likewise for *`inner-iterator`*. -/
def postIncrReturnsIter (I : IterTypes) : Bool := I.base.forward

/-- [range.lazy.split.outer] synopsis: `operator==` between two
*`outer-iterator`*s (and between two *`inner-iterator`*s) requires
`forward_range<`*`Base`*`>`. -/
def hasEquality (I : IterTypes) : Bool := I.base.forward

/-- [range.lazy.split.inner] synopsis: `iterator_concept =
`*`outer-iterator`*`<Const>::iterator_concept`. -/
def innerConcept (I : IterTypes) : IterTag := I.outerConcept

/-- [range.lazy.split.inner]/1 `iterator_category` of *`inner-iterator`*:
absent if *`Base`* does not model `forward_range`; otherwise
`forward_iterator_tag` if
`iterator_traits<iterator_t<`*`Base`*`>>::iterator_category` models
`derived_from<forward_iterator_tag>`, otherwise that category. -/
def innerCategory (I : IterTypes) : Option IterTag :=
  if I.base.forward then
    let cat := I.base.category.getD .input
    some (if cat.derivedFrom .forward then .forward else cat)
  else none

/-- [range.lazy.split.inner] synopsis: `value_type =
range_value_t<`*`Base`*`>`. -/
def innerValueType (I : IterTypes) : TyExpr :=
  .app1 .rangeValueT (TyExpr.maybeConst I.const (.param "V"))

/-- [range.lazy.split.inner] synopsis: `iter_swap` requires
`indirectly_swappable<iterator_t<`*`Base`*`>>`. -/
def hasIterSwap (I : IterTypes) : Bool := I.base.iterSwappable

/-- [range.lazy.split.outer] synopsis, [range.lazy.split.inner]/1 Both
`iterator_category` members are present exactly when the iterator concept is
`forward_iterator_tag`. -/
theorem category_present_iff (I : IterTypes) :
    (I.outerCategory.isSome = true ↔ I.outerConcept = .forward) ∧
      (I.innerCategory.isSome = true ↔ I.innerConcept = .forward) := by
  unfold outerCategory innerCategory innerConcept outerConcept
  cases I.base.forward <;> simp

/-- [range.lazy.split.inner]/1 The inner `iterator_category`, when present,
is never stronger than `forward_iterator_tag`. -/
theorem innerCategory_le_forward (I : IterTypes) (t : IterTag)
    (h : I.innerCategory = some t) : IterTag.forward.derivedFrom t = true := by
  unfold innerCategory at h
  split at h
  · simp only [Option.some.injEq] at h
    split at h
    · subst h; decide
    · subst h
      rename_i hn
      simp only [IterTag.derivedFrom, decide_eq_true_eq] at hn ⊢
      omega
  · cases h

end IterTypes

/-- [range.lazy.split.outer] synopsis: the converting constructor
*`outer-iterator`*`(`*`outer-iterator`*`<!Const> i)` requires `Const &&
convertible_to<iterator_t<V>, iterator_t<`*`Base`*`>>`. -/
def Types.outerConvertingCtor (T : Types) (c : Bool) : Bool := c && T.V.iterConvertible

/-- [range.lazy.split.inner] synopsis: `base() &&` requires
`forward_range<V>`. -/
def Types.innerHasRvalueBase (T : Types) : Bool := T.V.self.forward

/-! ## Abstract state -/

/-- [range.lazy.split.outer], [range.lazy.split.inner] The static facts the
dynamic semantics branch on (`if constexpr`). -/
structure Config where
  /-- `V` (equivalently *`Base`*, whenever an iterator exists) models
  `forward_range`. -/
  fwd : Bool
  /-- `some n` if `Pattern` models *`tiny-range`* with `Pattern::size() ==
  n`; `none` otherwise. -/
  tinySize : Option Nat
  deriving Repr, DecidableEq

/-- [range.lazy.split.view] The configuration of a specialization. -/
def Types.config (T : Types) : Config :=
  ⟨T.V.self.forward, if T.patternTiny.tinyRange then T.patternTiny.staticSize else none⟩

/-- [range.lazy.split.outer]/8 *`tiny-range`*`<Pattern>`. -/
def Config.tiny (c : Config) : Bool := c.tinySize.isSome

/-- [range.lazy.split.view] synopsis: the class template's constraint
`forward_range<V> || `*`tiny-range`*`<Pattern>` on a configuration. -/
def Config.wellFormed (c : Config) : Bool := c.fwd || c.tiny

variable {α : Type}

/-- [range.lazy.split.view] Abstract state of `lazy_split_view<V, Pattern>`:
the exposition-only members *`base_`*, *`pattern_`* and *`current_`*. -/
structure View (α : Type) where
  /-- *`base_`*. -/
  base : List α
  /-- *`pattern_`*. -/
  pattern : List α
  /-- *`current_`*: cached position (used only if `V` is not forward). -/
  current : NonPropagatingCache Nat := none
  deriving Repr, DecidableEq

/-- [range.lazy.split.view] A view value agrees with the static size of a
*`tiny-range`* pattern type. -/
def Config.consistent (c : Config) (v : View α) : Bool :=
  match c.tinySize with
  | some n => v.pattern.length == n && n ≤ 1
  | none => true

/-- [range.lazy.split.view]/1 `lazy_split_view(V base, Pattern pattern)`:
initializes *`base_`* with `std::move(base)` and *`pattern_`* with
`std::move(pattern)`. -/
def View.ctor (base pattern : List α) : View α := { base := base, pattern := pattern }

/-- [range.lazy.split.view]/2 `lazy_split_view(R&& r, range_value_t<R> e)`:
initializes *`base_`* with `views::all(std::forward<R>(r))` and *`pattern_`*
with `views::single(std::move(e))`. -/
def View.ctorElement (r : List α) (e : α) : View α := { base := r, pattern := [e] }

/-- [range.lazy.split.view]/1–2 The element constructor is the range
constructor applied to the single-element pattern. -/
theorem View.ctorElement_eq (r : List α) (e : α) : View.ctorElement r e = View.ctor r [e] := rfl

/-- [range.lazy.split.view] synopsis: `base()` returns (a copy of, or the
moved) *`base_`*. -/
def View.getBase (v : View α) : List α := v.base

/-- [range.lazy.split.outer] Abstract state of *`outer-iterator`*`<Const>`. -/
structure Outer where
  /-- Whether *`parent_`* points to the view (`false`: `nullptr`). -/
  attached : Bool := false
  /-- *`current_`* (meaningful only if `V` is forward). -/
  current : Nat := 0
  /-- *`trailing_empty_`*. -/
  trailingEmpty : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [range.lazy.split.outer.value] Abstract state of
*`outer-iterator`*`::value_type`: the member *`i_`*. -/
structure Value where
  i : Outer := {}
  deriving Repr, DecidableEq, Inhabited

/-- [range.lazy.split.inner] Abstract state of *`inner-iterator`*`<Const>`:
the members *`i_`* and *`incremented_`*. -/
structure Inner where
  i : Outer := {}
  incremented : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-! ## [range.lazy.split.outer] members -/

/-- [range.lazy.split.outer]/1 The notional member *`current`*:
*`current_`* if `V` models `forward_range`, and `*`*`parent_`*`->`*`current_`*
otherwise (which requires a parent whose cache is engaged). -/
def curGet (c : Config) (it : Outer) (v : View α) : Option Nat :=
  if c.fwd then some it.current else if it.attached then v.current else none

/-- [range.lazy.split.outer]/1 Assignment to the notional member
*`current`*. -/
def curSet (c : Config) (n : Nat) (it : Outer) (v : View α) : Outer × View α :=
  if c.fwd then ({ it with current := n }, v) else (it, { v with current := some n })

/-- [range.lazy.split.outer]/2 *`outer-iterator`*`(Parent& parent)
requires (!forward_range<Base>)`: initializes *`parent_`* with
`addressof(parent)`. -/
def Outer.ctorParent : Outer := { attached := true }

/-- [range.lazy.split.outer]/3 *`outer-iterator`*`(Parent& parent,
iterator_t<Base> current) requires forward_range<Base>`: initializes
*`parent_`* with `addressof(parent)` and *`current_`* with
`std::move(current)`. -/
def Outer.ctorCurrent (current : Nat) : Outer := { attached := true, current := current }

/-- [range.lazy.split.outer]/4 *`outer-iterator`*`(`*`outer-iterator`*`<!Const> i)`:
initializes *`parent_`*, *`current_`* and *`trailing_empty_`* from `i`'s. -/
def Outer.ctorConvert (i : Outer) : Outer :=
  { attached := i.attached, current := i.current, trailingEmpty := i.trailingEmpty }

/-- [range.lazy.split.outer]/4 The converting constructor preserves the
abstract state. -/
theorem Outer.ctorConvert_eq (i : Outer) : Outer.ctorConvert i = i := rfl

/-- [range.lazy.split.outer.value]/1 `value_type(`*`outer-iterator`*` i)`:
initializes *`i_`* with `std::move(i)`. -/
def Value.ctor (i : Outer) : Value := ⟨i⟩

/-- [range.lazy.split.outer]/5 `operator*`: equivalent to
`return value_type{*this};`. -/
def Outer.deref (it : Outer) : Value := Value.ctor it

section Eq
variable [BEq α]

/-- [range.lazy.split.outer]/6 The `do … while (++current != end)` loop of
`operator++` for a pattern that is not a *`tiny-range`*: at each position,
`mismatch` the remaining input against the pattern; on a full match move
*`current`* past it, set *`trailing_empty_`* if that is the end, and stop;
otherwise advance by one and stop at the end. `fuel` bounds the number of
iterations (`end - current` suffices). Returns the new *`current`* and
*`trailing_empty_`*. -/
def searchLoop (base pat : List α) (trailing : Bool) : Nat → Nat → Nat × Bool
  | 0, cur => (cur, trailing)
  | f + 1, cur =>
    let m := mismatchFrom base cur pat
    if m.2 = pat.length then (m.1, if m.1 = base.length then true else trailing)
    else if cur + 1 = base.length then (cur + 1, trailing)
    else searchLoop base pat trailing f (cur + 1)

/-- [range.lazy.split.outer]/6 `operator++()` of *`outer-iterator`*. At the
end, only *`trailing_empty_`* is cleared. With an empty pattern, advance by
one element. With a *`tiny-range`* pattern, `find` the delimiter and step
over it, setting *`trailing_empty_`* if that reaches the end or (so that an
input range is not inspected further) if `V` is not forward. Otherwise run
the search loop. -/
def Outer.incr (c : Config) (it : Outer) (v : View α) : Option (Outer × View α) :=
  if it.attached then
    match curGet c it v with
    | none => none
    | some cur =>
      let endPos := v.base.length
      if cur = endPos then some ({ it with trailingEmpty := false }, v)
      else if cur < endPos then
        match v.pattern with
        | [] => some (curSet c (cur + 1) it v)
        | p :: _ =>
          if c.tiny then
            let cur1 := findFrom v.base cur p
            if cur1 ≠ endPos then
              let cur2 := cur1 + 1
              let it' := if cur2 = endPos || !c.fwd then { it with trailingEmpty := true } else it
              some (curSet c cur2 it' v)
            else some (curSet c cur1 it v)
          else
            let r := searchLoop v.base v.pattern it.trailingEmpty (endPos - cur) cur
            some (curSet c r.1 { it with trailingEmpty := r.2 } v)
      else none
  else none

/-- [range.lazy.split.outer] synopsis: `void operator++(int)`: `++*this`. -/
def Outer.postIncrVoid (c : Config) (it : Outer) (v : View α) : Option (Outer × View α) :=
  Outer.incr c it v

/-- [range.lazy.split.outer] synopsis: the defaulted
`outer-iterator operator++(int) requires forward_range<Base>`: returns the
old value and increments. -/
def Outer.postIncr (c : Config) (it : Outer) (v : View α) : Option (Outer × Outer × View α) :=
  (Outer.incr c it v).map fun r => (it, r.1, r.2)

end Eq

/-- [range.lazy.split.outer]/7 `operator==(x, y)`:
`x.current_ == y.current_ && x.trailing_empty_ == y.trailing_empty_`. -/
def Outer.eq (x y : Outer) : Bool :=
  x.current == y.current && x.trailingEmpty == y.trailingEmpty

/-- [range.lazy.split.outer]/8 `operator==(x, default_sentinel)`:
`x.current == ranges::end(x.parent_->base_) && !x.trailing_empty_`. -/
def Outer.eqDefault (c : Config) (x : Outer) (v : View α) : Option Bool :=
  if x.attached then (curGet c x v).map fun cur => cur == v.base.length && !x.trailingEmpty
  else none

/-! ## [range.lazy.split.outer.value] members -/

/-- [range.lazy.split.inner]/2 *`inner-iterator`*`(`*`outer-iterator`*`<Const> i)`:
initializes *`i_`* with `std::move(i)` (and *`incremented_`* with its default
member initializer `false`). -/
def Inner.ctor (i : Outer) : Inner := { i := i }

/-- [range.lazy.split.outer.value]/2 `begin()`: equivalent to
`return `*`inner-iterator`*`<Const>{i_};`. -/
def Value.begin (x : Value) : Inner := Inner.ctor x.i

/-- [range.lazy.split.outer.value]/3 `end()`: equivalent to
`return default_sentinel;` (the unique value of `default_sentinel_t`). -/
def Value.end_ (_ : Value) : Unit := ()

/-! ## [range.lazy.split.inner] members -/

/-- [range.lazy.split.inner]/3–4 `base()`: equivalent to
`return i_.`*`current`*`;` (by reference for `const &`, moved for `&&`). -/
def Inner.base (c : Config) (x : Inner) (v : View α) : Option Nat := curGet c x.i v

/-- [range.lazy.split.inner] synopsis: `operator*` returns
`*i_.`*`current`*. -/
def Inner.deref (c : Config) (x : Inner) (v : View α) : Option α :=
  (curGet c x.i v).bind (v.base[·]?)

/-- [range.lazy.split.inner]/5 `operator++()`: sets *`incremented_`*; if
*`Base`* is not forward and `Pattern::size() == 0`, returns; otherwise
`++i_.`*`current`*. Incrementing *`current`* at the end of the base is
undefined. -/
def Inner.incr (c : Config) (x : Inner) (v : View α) : Option (Inner × View α) :=
  let x1 := { x with incremented := true }
  if !c.fwd && c.tinySize == some 0 then some (x1, v)
  else
    match curGet c x.i v with
    | some cur =>
      if cur < v.base.length then
        let r := curSet c (cur + 1) x.i v
        some ({ x1 with i := r.1 }, r.2)
      else none
    | none => none

/-- [range.lazy.split.inner] synopsis: `void operator++(int)`: `++*this`. -/
def Inner.postIncrVoid (c : Config) (x : Inner) (v : View α) : Option (Inner × View α) :=
  Inner.incr c x v

/-- [range.lazy.split.inner] synopsis: the defaulted
`inner-iterator operator++(int) requires forward_range<Base>`. -/
def Inner.postIncr (c : Config) (x : Inner) (v : View α) : Option (Inner × Inner × View α) :=
  (Inner.incr c x v).map fun r => (x, r.1, r.2)

/-- [range.lazy.split.inner]/6 `operator==(x, y)`:
`x.i_.`*`current`*` == y.i_.`*`current`*. -/
def Inner.eq (x y : Inner) : Bool := x.i.current == y.i.current

section Eq
variable [BEq α]

/-- [range.lazy.split.inner]/7 The `do … while (++cur != end)` loop of the
comparison with `default_sentinel` for a pattern that is not a
*`tiny-range`*, on the remaining input and the remaining pattern (both
non-empty on entry): `false` on the first mismatch, `true` if the pattern is
exhausted, `false` if the input is exhausted first. -/
def matchLoop : List α → List α → Bool
  | x :: xs, p :: ps =>
    if x != p then false
    else if ps.isEmpty then true
    else if xs.isEmpty then false
    else matchLoop xs ps
  | _, _ => false

/-- [range.lazy.split.inner]/7 The loop decides whether the (non-empty)
pattern is a prefix of the remaining input, provided `==` is symmetric (as
`indirectly_comparable` with `ranges::equal_to` requires,
[concept.equalitycomparable]). -/
theorem matchLoop_eq_isPrefixOf (hsymm : ∀ a b : α, (a == b) = (b == a))
    (l pat : List α) (hp : pat ≠ []) : matchLoop l pat = pat.isPrefixOf l := by
  induction l generalizing pat with
  | nil => cases pat <;> simp_all [matchLoop]
  | cons x xs ih =>
    cases pat with
    | nil => exact absurd rfl hp
    | cons p ps =>
      simp only [matchLoop, List.isPrefixOf, bne, hsymm x p]
      cases hpx : p == x
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
        cases ps with
        | nil => simp
        | cons q qs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
          cases xs with
          | nil => simp
          | cons y ys =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
            exact ih (q :: qs) (by simp)

/-- [range.lazy.split.inner]/7 `operator==(x, default_sentinel)`: `true` at
the end of the base; with an empty pattern, *`incremented_`*; otherwise
whether the delimiter starts at *`current`* — a single element comparison
for a *`tiny-range`* pattern, the matching loop in general. -/
def Inner.eqDefault (c : Config) (x : Inner) (v : View α) : Option Bool :=
  if x.i.attached then
    match curGet c x.i v with
    | none => none
    | some cur =>
      if cur = v.base.length then some true
      else if cur < v.base.length then
        if v.pattern.isEmpty then some x.incremented
        else if c.tiny then
          match v.base[cur]?, v.pattern.head? with
          | some a, some p => some (a == p)
          | _, _ => none
        else some (matchLoop (v.base.drop cur) v.pattern)
      else none
  else none

end Eq

/-- [range.lazy.split.inner] synopsis: `iter_move(i)` returns
`ranges::iter_move(i.i_.`*`current`*`)`; in the value model, the element
denoted. -/
def Inner.iterMove (c : Config) (x : Inner) (v : View α) : Option α := Inner.deref c x v

/-- [range.lazy.split.inner]/8 `iter_swap(x, y)`: equivalent to
`ranges::iter_swap(x.i_.`*`current`*`, y.i_.`*`current`*`)`: the two denoted
elements of the base are exchanged. -/
def Inner.iterSwap (c : Config) (x y : Inner) (v : View α) : Option (View α) :=
  match curGet c x.i v, curGet c y.i v with
  | some i, some j =>
    match v.base[i]?, v.base[j]? with
    | some a, some b => some { v with base := (v.base.set i b).set j a }
    | _, _ => none
  | _, _ => none

/-! ## [range.lazy.split.view] `begin` and `end` -/

/-- [range.lazy.split.view] synopsis, `begin()`: if `forward_range<V>`,
*`outer-iterator`*`{*this, ranges::begin(base_)}`; otherwise set
*`current_`* to `ranges::begin(base_)` and return
*`outer-iterator`*`<false>{*this}`. -/
def View.begin (c : Config) (v : View α) : Outer × View α :=
  if c.fwd then (Outer.ctorCurrent 0, v)
  else (Outer.ctorParent, { v with current := some 0 })

/-- [range.lazy.split.view] synopsis, `end()` (and the iterator branch of
`end() const`): *`outer-iterator`*`{*this, ranges::end(base_)}`. -/
def View.endIter (v : View α) : Outer := Outer.ctorCurrent v.base.length

/-- [range.lazy.split.view], [range.lazy.split.outer]/8 The iterator
returned by `end()` compares equal to `default_sentinel`. -/
theorem endIter_eqDefault (t : Option Nat) (v : View α) :
    Outer.eqDefault ⟨true, t⟩ v.endIter v = some true := by
  simp [Outer.eqDefault, View.endIter, Outer.ctorCurrent, curGet]

/-! ## Iteration -/

section Eq
variable [BEq α]

/-- [range.lazy.split.outer.value] The elements of one subrange: the loop
`for (auto it = value.begin(); it != default_sentinel; ++it) yield *it;`
with at most `fuel` increments. Also returns the final view state (the
shared *`current_`* moves when `V` is not forward). -/
def innerDrain (c : Config) : Nat → Inner → View α → Option (List α × View α)
  | 0, x, v =>
    match Inner.eqDefault c x v with
    | some true => some ([], v)
    | _ => none
  | f + 1, x, v =>
    match Inner.eqDefault c x v with
    | none => none
    | some true => some ([], v)
    | some false =>
      match Inner.deref c x v, Inner.incr c x v with
      | some a, some r => (innerDrain c f r.1 r.2).map fun res => (a :: res.1, res.2)
      | _, _ => none

/-- [range.lazy.split.overview]/1 The subranges produced by the nested loop
`for (auto word : view) for (auto ch : word) yield ch;` starting from outer
iterator `it`, with at most `fuel` outer increments. -/
def outerDrain (c : Config) : Nat → Outer → View α → Option (List (List α))
  | 0, it, v =>
    match Outer.eqDefault c it v with
    | some true => some []
    | _ => none
  | f + 1, it, v =>
    match Outer.eqDefault c it v with
    | none => none
    | some true => some []
    | some false =>
      match innerDrain c (v.base.length + 1) it.deref.begin v with
      | some (seg, v') =>
        match Outer.incr c it v' with
        | some r => (outerDrain c f r.1 r.2).map (seg :: ·)
        | none => none
      | none => none

/-- [range.lazy.split.overview]/1 The sequence of subranges of a
`lazy_split_view`, each fully traversed before the outer iterator is
incremented. -/
def toLists (c : Config) (v : View α) : Option (List (List α)) :=
  let b := v.begin c
  outerDrain c (v.base.length + 1) b.1 b.2

end Eq

/-- [range.lazy.split.overview]/2 `views::lazy_split(E, F)` with a range
delimiter, semantically. -/
def viewsLazySplit (e f : List α) : View α := View.ctor e f

/-- [range.lazy.split.overview]/2 `views::lazy_split(E, F)` with a
single-element delimiter (second deduction guide), semantically. -/
def viewsLazySplitElement (e : List α) (f : α) : View α := View.ctorElement e f

/-! ### Examples -/

/-- [range.lazy.split.overview]/3 (example) The output of
`for (auto word : str | views::lazy_split(' ')) { for (char ch : word)
cout << ch; cout << '*'; }`. -/
def examplePrint (c : Config) (str : String) : Option String :=
  (toLists c (viewsLazySplitElement str.toList ' ')).map fun words =>
    String.join (words.map fun w => String.ofList w ++ "*")

/-- [range.lazy.split.view] The configurations permitted by the class
constraints for a given pattern value: `V` forward with any pattern, and
(forward or not) a *`tiny-range`* pattern type when the pattern has at most
one element. -/
def configsFor (pat : List α) : List Config :=
  ⟨true, none⟩ ::
    (if pat.length ≤ 1 then [⟨true, some pat.length⟩, ⟨false, some pat.length⟩] else [])

/-- [range.lazy.split.overview]/1 Every permitted configuration produces
the subranges given by the reference semantics `splitSpec`. -/
def agrees [BEq α] (base pat : List α) : Bool :=
  (configsFor pat).all fun c =>
    c.wellFormed && c.consistent (viewsLazySplit base pat) &&
      toLists c (viewsLazySplit base pat) == some (splitSpec base pat)

-- [range.lazy.split.overview]/3: prints `the*quick*brown*fox*`.
#guard examplePrint ⟨true, some 1⟩ "the quick brown fox" == some "the*quick*brown*fox*"
#guard examplePrint ⟨false, some 1⟩ "the quick brown fox" == some "the*quick*brown*fox*"
#guard examplePrint ⟨true, none⟩ "the quick brown fox" == some "the*quick*brown*fox*"
#guard agrees "the quick brown fox".toList [' ']
#guard agrees "the  quick ".toList [' ']
#guard agrees " ".toList [' ']
#guard agrees "".toList [' ']
#guard agrees "abc".toList []
#guard agrees "a--b-c--".toList "--".toList
#guard agrees "--a----b-".toList "--".toList
#guard agrees "aaa".toList "aa".toList
#guard agrees "xabababy".toList "abab".toList
-- A trailing delimiter yields a trailing empty subrange ([range.lazy.split.outer]/6).
#guard toLists ⟨true, some 1⟩ (viewsLazySplitElement [1, 0, 2, 0] 0) == some [[1], [2], []]
#guard (Outer.incr ⟨true, some 1⟩ (Outer.ctorCurrent 2) (viewsLazySplitElement [1, 0, 2, 0] 0)).map
  (·.1) == some { attached := true, current := 4, trailingEmpty := true }
-- Incrementing the inner iterator past the end of the base is undefined.
#guard behaviorOf (Inner.incr ⟨true, some 1⟩ (Inner.ctor (Outer.ctorCurrent 2))
  (viewsLazySplitElement [1, 2] 0)) == .undefined
-- `iter_swap` exchanges base elements.
#guard (Inner.iterSwap ⟨true, some 1⟩ (Inner.ctor (Outer.ctorCurrent 0))
  (Inner.ctor (Outer.ctorCurrent 2)) (viewsLazySplitElement [1, 0, 2] 0)).map (·.base) ==
    some [2, 0, 1]

end LazySplit
end CppStd.Ranges.Part04
