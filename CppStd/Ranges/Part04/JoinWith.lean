import CppStd.Ranges.Part04.Basic

/-!
# [range.join.with] Join with view

`join_with_view` flattens a view of ranges, inserting every element of a
delimiter (the *pattern*) between consecutive inner ranges
([range.join.with.overview]/1).

The file follows the same plan as `Join.lean`: a static part (which members
exist, what the typedefs denote) and a dynamic part (abstract state and each
member function as a state transformer), followed by the draft's example.
-/

namespace CppStd.Ranges.Part04
namespace JoinWith

/-! ## [range.join.with.overview] -/

/-- [range.join.with.overview]/2 `views::join_with(E, F)` is
expression-equivalent to `join_with_view(E, F)` (class template argument
deduction, parentheses). -/
def adaptor : AdaptorExpansion where
  arity := 2
  template := .joinWithView
  explicitArgs := none
  braced := false

/-- [range.join.with.view] synopsis: the first deduction guide
`template<class R, class P> join_with_view(R&&, P&&)
-> join_with_view<views::all_t<R>, views::all_t<P>>`. -/
def deductionGuideRange : DeductionGuide where
  template := .joinWithView
  rConstraint := none
  params := [.app1 .fwdRef (.param "R"), .app1 .fwdRef (.param "P")]
  result := .app2 .joinWithView (.app1 .allT (.param "R")) (.app1 .allT (.param "P"))

/-- [range.join.with.view] synopsis: the second deduction guide
`template<input_range R> join_with_view(R&&, range_value_t<range_reference_t<R>>)
-> join_with_view<views::all_t<R>, single_view<range_value_t<range_reference_t<R>>>>`. -/
def deductionGuideElement : DeductionGuide where
  template := .joinWithView
  rConstraint := some .input
  params := [.app1 .fwdRef (.param "R"),
    .app1 .rangeValueT (.app1 .rangeReferenceT (.param "R"))]
  result := .app2 .joinWithView (.app1 .allT (.param "R"))
    (.app1 .singleView (.app1 .rangeValueT (.app1 .rangeReferenceT (.param "R"))))

/-! ## [range.join.with.view] static structure -/

/-- [range.join.with.view] synopsis: the template arguments `V` and
`Pattern` of `join_with_view<V, Pattern>` with the facts the synopsis
consults. `input_range<V>` and `input_range<range_reference_t<V>>` are
carried by the presence of the `RangeInfo`s. -/
structure Types where
  /-- `V` and `const V`. -/
  V : ViewInfo
  /-- `Pattern` and `const Pattern`. -/
  pattern : ViewInfo
  /-- *`InnerRng`* `= range_reference_t<V>` as a range. -/
  inner : RangeInfo
  /-- `range_reference_t<const V>` as a range, if `const V` is a range whose
  reference type models `input_range`. -/
  innerConst : Option RangeInfo := none
  /-- *`concatable`*`<range_reference_t<V>, Pattern>` ([range.concat.view]). -/
  concatable : Bool := true
  /-- *`concatable`*`<range_reference_t<const V>, const Pattern>`. -/
  concatableConst : Bool := true
  /-- `convertible_to<iterator_t<`*`InnerRng`*`>, `*`InnerIter`*`>` for the
  `Const = true` iterator. -/
  innerIterConvertible : Bool := true
  /-- `constructible_from<V, views::all_t<R>>` for the argument type `R` of
  the element constructor. -/
  vConstructibleFromAll : Bool := true
  /-- `constructible_from<Pattern, single_view<range_value_t<`*`InnerRng`*`>>>`. -/
  patternConstructibleFromSingle : Bool := false

/-- [range.join.with.view] synopsis: the *requires-clause* and
*type-constraint*s of the class template: `forward_range<Pattern>`,
`view<V>`, `view<Pattern>` and
*`concatable`*`<range_reference_t<V>, Pattern>`. -/
def Types.constraints (T : Types) : Requirement where
  holds := T.pattern.self.forward = true ∧ T.V.isView = true ∧ T.pattern.isView = true ∧
    T.concatable = true
  onViolation := .illFormed

/-- [range.join.with.view] synopsis: member *`outer_it_`* is "present only
if `forward_range<V>` is `false`". -/
def Types.hasOuterCache (T : Types) : Bool := !T.V.self.forward

/-- [range.join.with.view] synopsis: member *`inner_`* is "present only if
`is_reference_v<`*`InnerRng`*`>` is `false`". -/
def Types.hasInnerCache (T : Types) : Bool := !T.V.self.refIsReference

/-- [range.join.with.view] synopsis: `join_with_view() requires
default_initializable<V> && default_initializable<Pattern>`. -/
def Types.hasDefaultCtor (T : Types) : Bool :=
  T.V.defaultInitializable && T.pattern.defaultInitializable

/-- [range.join.with.view] synopsis: the constructor
`join_with_view(R&& r, range_value_t<`*`InnerRng`*`> e)` requires
`constructible_from<V, views::all_t<R>> &&
constructible_from<Pattern, single_view<range_value_t<`*`InnerRng`*`>>>`. -/
def Types.hasElementCtor (T : Types) : Bool :=
  T.vConstructibleFromAll && T.patternConstructibleFromSingle

/-- [range.join.with.view] synopsis: `base() const &` requires
`copy_constructible<V>`. -/
def Types.hasBaseConstLvalue (T : Types) : Bool := T.V.copyConstructible

/-- [range.join.with.view] synopsis, `begin()`: the `Const` argument of the
returned *`iterator`*: `use_const = `*`simple-view`*`<V> &&
is_reference_v<`*`InnerRng`*`> && `*`simple-view`*`<Pattern>` when
`forward_range<V>`, else `false`. -/
def Types.beginConst (T : Types) : Bool :=
  if T.V.self.forward then T.V.simple && T.V.self.refIsReference && T.pattern.simple else false

/-- [range.join.with.view] synopsis: the *requires-clause* shared by
`begin() const` and `end() const`: `forward_range<const V> &&
forward_range<const Pattern> && is_reference_v<range_reference_t<const V>> &&
input_range<range_reference_t<const V>> &&
`*`concatable`*`<range_reference_t<const V>, const Pattern>`. -/
def Types.constIterable (T : Types) : Bool :=
  match T.V.const, T.innerConst, T.pattern.const with
  | some cv, some _, some cp =>
    cv.forward && cp.forward && cv.refIsReference && T.concatableConst
  | _, _, _ => false

/-- [range.join.with.view] synopsis: what `end()` returns:
*`iterator`*`<C>` or *`sentinel`*`<C>`. -/
inductive EndKind where
  | iterator (const : Bool)
  | sentinel (const : Bool)
  deriving Repr, DecidableEq

/-- [range.join.with.view] synopsis, `end()`: an *`iterator`* if `V` and
*`InnerRng`* are forward common ranges and *`InnerRng`* is a reference type,
otherwise a *`sentinel`*; `Const` is
*`simple-view`*`<V> && `*`simple-view`*`<Pattern>`. -/
def Types.endKind (T : Types) : EndKind :=
  if T.V.self.forward && T.V.self.refIsReference && T.inner.forward &&
      T.V.self.common && T.inner.common then
    .iterator (T.V.simple && T.pattern.simple)
  else .sentinel (T.V.simple && T.pattern.simple)

/-- [range.join.with.view] synopsis, `end() const`: `none` if the
overload's constraints are not satisfied. -/
def Types.constEndKind (T : Types) : Option EndKind :=
  match T.V.const, T.innerConst with
  | some cv, some ic =>
    if T.constIterable then
      some (if ic.forward && cv.common && ic.common then .iterator true else .sentinel true)
    else none
  | _, _ => none

/-- [range.join.with.view] `end() const` exists exactly when `begin() const`
does. -/
theorem Types.constEndKind_isSome (T : Types) :
    T.constEndKind.isSome = T.constIterable := by
  unfold Types.constEndKind
  cases h1 : T.V.const <;> cases h2 : T.innerConst <;> cases h3 : T.pattern.const <;>
    simp [Types.constIterable, h1, h2, h3]
  split <;> simp_all

/-! ## [range.join.with.iterator] static structure -/

/-- [range.join.with.iterator] synopsis: *`Base`*, *`InnerBase`* and
*`PatternBase`* for one specialization *`iterator`*`<Const>`. -/
structure IterTypes where
  /-- Value of the template parameter `Const`. -/
  const : Bool
  /-- *`Base`* `= `*`maybe-const`*`<Const, V>`. -/
  base : RangeInfo
  /-- *`InnerBase`* `= range_reference_t<`*`Base`*`>` as a range. -/
  inner : RangeInfo
  /-- *`PatternBase`* `= `*`maybe-const`*`<Const, Pattern>`. -/
  pattern : RangeInfo
  /-- `is_reference_v<common_reference_t<iter_reference_t<`*`InnerIter`*`>,
  iter_reference_t<`*`PatternIter`*`>>>`. -/
  commonRefIsReference : Bool := true
  /-- `indirectly_swappable<`*`InnerIter`*`, `*`PatternIter`*`>`. -/
  innerPatternSwappable : Bool := false
  deriving Repr, DecidableEq

/-- [range.join.with.iterator] synopsis: the aliases of
*`iterator`*`<Const>`; `none` when the `const` types are not ranges. -/
def Types.iter (T : Types) (c : Bool) (commonRefIsReference innerPatternSwappable : Bool) :
    Option IterTypes :=
  if c then
    match T.V.const, T.innerConst, T.pattern.const with
    | some b, some i, some p => some ⟨true, b, i, p, commonRefIsReference, innerPatternSwappable⟩
    | _, _, _ => none
  else some ⟨false, T.V.self, T.inner, T.pattern.self, commonRefIsReference,
    innerPatternSwappable⟩

namespace IterTypes

/-- [range.join.with.iterator] synopsis: *`ref-is-glvalue`* `=
is_reference_v<`*`InnerBase`*`>`. -/
def refIsGlvalue (I : IterTypes) : Bool := I.base.refIsReference

/-- [range.join.with.iterator] synopsis: member *`outer_it_`* is "present
only if *`Base`* models `forward_range`". -/
def hasOuterMember (I : IterTypes) : Bool := I.base.forward

/-- [range.join.with.iterator]/1 `iterator_concept`. -/
def iteratorConcept (I : IterTypes) : IterTag :=
  if I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectionalCommon &&
      I.pattern.bidirectionalCommon then .bidirectional
  else if I.refIsGlvalue && I.base.forward && I.inner.forward then .forward
  else .input

/-- [range.join.with.iterator]/2 `iterator_category`, declared iff
*`ref-is-glvalue`* and *`Base`* and *`InnerBase`* are forward (`none` = not
declared). *`OUTERC`*, *`INNERC`*, *`PATTERNC`* are the
`iterator_category` members of the three iterator types' traits. -/
def iteratorCategory (I : IterTypes) : Option IterTag :=
  if I.refIsGlvalue && I.base.forward && I.inner.forward then
    let outerC := I.base.category.getD .input
    let innerC := I.inner.category.getD .input
    let patternC := I.pattern.category.getD .input
    if !I.commonRefIsReference then some .input
    else if outerC.derivedFrom .bidirectional && innerC.derivedFrom .bidirectional &&
        patternC.derivedFrom .bidirectional && I.inner.common && I.pattern.common then
      some .bidirectional
    else if outerC.derivedFrom .forward && innerC.derivedFrom .forward &&
        patternC.derivedFrom .forward then some .forward
    else some .input
  else none

/-- [range.join.with.iterator] synopsis: *`InnerIter`* `=
iterator_t<range_reference_t<`*`Base`*`>>` as a type expression. -/
def innerIterTy (I : IterTypes) : TyExpr :=
  .app1 .iteratorT (.app1 .rangeReferenceT (TyExpr.maybeConst I.const (.param "V")))

/-- [range.join.with.iterator] synopsis: *`PatternIter`* `=
iterator_t<`*`maybe-const`*`<Const, Pattern>>` as a type expression. -/
def patternIterTy (I : IterTypes) : TyExpr :=
  .app1 .iteratorT (TyExpr.maybeConst I.const (.param "Pattern"))

/-- [range.join.with.iterator] synopsis: *`OuterIter`* `=
iterator_t<`*`Base`*`>` as a type expression. -/
def outerIterTy (I : IterTypes) : TyExpr :=
  .app1 .iteratorT (TyExpr.maybeConst I.const (.param "V"))

/-- [range.join.with.iterator]/3 `value_type =
common_type_t<iter_value_t<`*`InnerIter`*`>, iter_value_t<`*`PatternIter`*`>>`. -/
def valueType (I : IterTypes) : TyExpr :=
  .app2 .commonTypeT (.app1 .iterValueT I.innerIterTy) (.app1 .iterValueT I.patternIterTy)

/-- [range.join.with.iterator]/4 `difference_type =
common_type_t<iter_difference_t<`*`OuterIter`*`>,
iter_difference_t<`*`InnerIter`*`>, iter_difference_t<`*`PatternIter`*`>>`. -/
def differenceType (I : IterTypes) : TyExpr :=
  .app3 .commonTypeT (.app1 .iterDifferenceT I.outerIterTy)
    (.app1 .iterDifferenceT I.innerIterTy) (.app1 .iterDifferenceT I.patternIterTy)

/-- [range.join.with.iterator]/12 The return type `reference` of
`operator*`: `common_reference_t<iter_reference_t<`*`InnerIter`*`>,
iter_reference_t<`*`PatternIter`*`>>`. -/
def referenceType (I : IterTypes) : TyExpr :=
  .app2 .commonReferenceT (.app1 .iterReferenceT I.innerIterTy)
    (.app1 .iterReferenceT I.patternIterTy)

/-- [range.join.with.iterator] synopsis: the return type `rvalue_reference`
of `iter_move`: `common_reference_t<iter_rvalue_reference_t<`*`InnerIter`*`>,
iter_rvalue_reference_t<`*`PatternIter`*`>>`. -/
def rvalueReferenceType (I : IterTypes) : TyExpr :=
  .app2 .commonReferenceT (.app1 .iterRvalueReferenceT I.innerIterTy)
    (.app1 .iterRvalueReferenceT I.patternIterTy)

/-- [range.join.with.iterator] synopsis: the postfix `operator++(int)`
returning *`iterator`* requires *`ref-is-glvalue`* `&&
forward_iterator<`*`OuterIter`*`> && forward_iterator<`*`InnerIter`*`>`. -/
def postIncrReturnsIter (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.forward && I.inner.forward

/-- [range.join.with.iterator] synopsis: `operator--` requires
*`ref-is-glvalue`* `&& bidirectional_range<`*`Base`*`> &&
`*`bidirectional-common`*`<`*`InnerBase`*`> &&
`*`bidirectional-common`*`<`*`PatternBase`*`>`. -/
def hasDecrement (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectionalCommon &&
    I.pattern.bidirectionalCommon

/-- [range.join.with.iterator] synopsis: `operator==(iterator, iterator)`
requires *`ref-is-glvalue`* `&& forward_range<`*`Base`*`> &&
equality_comparable<`*`InnerIter`*`>`. -/
def hasEquality (I : IterTypes) : Bool :=
  I.refIsGlvalue && I.base.forward && I.inner.iterEqComparable

/-- [range.join.with.iterator] synopsis: `iter_swap` requires
`indirectly_swappable<`*`InnerIter`*`, `*`PatternIter`*`>`. -/
def hasIterSwap (I : IterTypes) : Bool := I.innerPatternSwappable

/-- [range.join.with.iterator]/1 The iterator is bidirectional exactly when
`operator--` is available. -/
theorem concept_bidirectional_iff (I : IterTypes) :
    I.iteratorConcept = .bidirectional ↔ I.hasDecrement = true := by
  unfold iteratorConcept hasDecrement
  split
  · simp_all
  · split <;> simp_all

/-- [range.join.with.iterator]/1–2 `iterator_category` is declared if and
only if `iterator_concept` is not `input_iterator_tag`. -/
theorem category_declared_iff (I : IterTypes) :
    I.iteratorCategory.isSome = true ↔ I.iteratorConcept ≠ .input := by
  unfold iteratorCategory iteratorConcept
  by_cases h : (I.refIsGlvalue && I.base.forward && I.inner.forward) = true
  · simp only [h, ite_true]
    constructor
    · intro _; split <;> simp
    · intro _; split <;> (try split) <;> (try split) <;> simp
  · have hb : ¬ (I.refIsGlvalue && I.base.bidirectional && I.inner.bidirectionalCommon &&
        I.pattern.bidirectionalCommon) = true := by
      intro hb; apply h
      simp only [Bool.and_eq_true, RangeInfo.bidirectionalCommon] at hb ⊢
      exact ⟨⟨hb.1.1.1, RangeInfo.models_mono hb.1.1.2 (by decide)⟩,
        RangeInfo.models_mono hb.1.2.1 (by decide)⟩
    simp [h, hb]

/-- [range.join.with.iterator]/2 If the common reference type is not a
reference, a declared `iterator_category` is `input_iterator_tag`. -/
theorem category_input_of_not_reference (I : IterTypes) (t : IterTag)
    (hr : I.commonRefIsReference = false) (h : I.iteratorCategory = some t) : t = .input := by
  unfold iteratorCategory at h
  split at h
  · simp [hr] at h; exact h.symm
  · cases h

end IterTypes

/-- [range.join.with.iterator] synopsis: the converting constructor
*`iterator`*`(`*`iterator`*`<!Const>)` requires `Const &&
convertible_to<iterator_t<V>, `*`OuterIter`*`> &&
convertible_to<iterator_t<`*`InnerRng`*`>, `*`InnerIter`*`> &&
convertible_to<iterator_t<Pattern>, `*`PatternIter`*`>`. -/
def Types.iterConvertingCtor (T : Types) (c : Bool) : Bool :=
  c && T.V.iterConvertible && T.innerIterConvertible && T.pattern.iterConvertible

/-- [range.join.with.iterator]/11 (note) `Const` can only be `true` when
*`Base`* models `forward_range`. -/
theorem Types.const_iter_forward (T : Types) (a b : Bool) (h : T.constIterable = true) :
    ∃ I, T.iter true a b = some I ∧ I.base.forward = true := by
  unfold Types.constIterable at h
  unfold Types.iter
  cases hc : T.V.const <;> cases hi : T.innerConst <;> cases hp : T.pattern.const <;> simp_all

/-! ## [range.join.with.sentinel] static structure -/

/-- [range.join.with.sentinel] synopsis: the converting constructor
*`sentinel`*`(`*`sentinel`*`<!Const>)` requires `Const &&
convertible_to<sentinel_t<V>, sentinel_t<`*`Base`*`>>`. -/
def Types.sentinelConvertingCtor (T : Types) (c : Bool) : Bool := c && T.V.sentConvertible

/-- [range.join.with.sentinel] synopsis: `operator==(const
`*`iterator`*`<OtherConst>&, const `*`sentinel`*`<Const>&)` requires
`sentinel_for<sentinel_t<`*`Base`*`>, iterator_t<`*`maybe-const`*`<OtherConst, V>>>`. -/
def Types.sentinelComparable (T : Types) (c otherConst : Bool) : Bool :=
  T.V.sentinelFor c otherConst

/-! ## Abstract state -/

/-- [range.join.with.iterator] The two static facts the dynamic semantics
of *`iterator`*`<Const>` branches on (`if constexpr`). -/
structure Config where
  /-- *`Base`* models `forward_range`. -/
  fwd : Bool
  /-- *`ref-is-glvalue`*. -/
  refGl : Bool
  deriving Repr, DecidableEq

/-- [range.join.with.iterator] The configuration of a specialization. -/
def IterTypes.config (I : IterTypes) : Config := ⟨I.base.forward, I.refIsGlvalue⟩

variable {α : Type}

/-- [range.join.with.view] Abstract state of `join_with_view<V, Pattern>`:
the exposition-only members *`base_`*, *`outer_it_`*, *`inner_`* and
*`pattern_`*. -/
structure View (α : Type) where
  /-- *`base_`*: the underlying view, a sequence of inner ranges. -/
  base : List (List α)
  /-- *`pattern_`*: the delimiter. -/
  pattern : List α
  /-- *`outer_it_`*: cached outer iterator (used only if `V` is not forward). -/
  outerIt : NonPropagatingCache Nat := none
  /-- *`inner_`*: cached inner range (used only if *`InnerRng`* is not a
  reference). -/
  inner : NonPropagatingCache (List α) := none
  deriving Repr, DecidableEq

/-- [range.join.with.view]/1 `join_with_view(V base, Pattern pattern)`:
initializes *`base_`* with `std::move(base)` and *`pattern_`* with
`std::move(pattern)`. -/
def View.ctor (base : List (List α)) (pattern : List α) : View α :=
  { base := base, pattern := pattern }

/-- [range.join.with.view]/2 `join_with_view(R&& r,
range_value_t<`*`InnerRng`*`> e)`: initializes *`base_`* with
`views::all(std::forward<R>(r))` and *`pattern_`* with
`views::single(std::move(e))`. -/
def View.ctorElement (r : List (List α)) (e : α) : View α :=
  { base := r, pattern := [e] }

/-- [range.join.with.view]/1–2 The element constructor is the range
constructor applied to the single-element pattern. -/
theorem View.ctorElement_eq (r : List (List α)) (e : α) :
    View.ctorElement r e = View.ctor r [e] := rfl

/-- [range.join.with.view] synopsis: `base()` returns (a copy of, or the
moved) *`base_`*. -/
def View.getBase (v : View α) : List (List α) := v.base

/-- [range.join.with.iterator] synopsis: the state of *`inner_it_`*, a
`variant<`*`PatternIter`*`, `*`InnerIter`*`>`: alternative 0 is a position in
the pattern, alternative 1 a position in the current inner range. -/
inductive InnerIt where
  | pattern (i : Nat)
  | inner (i : Nat)
  deriving Repr, DecidableEq

/-- [range.join.with.iterator] synopsis: `inner_it_.index()`. -/
def InnerIt.index : InnerIt → Nat
  | .pattern _ => 0
  | .inner _ => 1

/-- [range.join.with.iterator] synopsis: the position held by *`inner_it_`*
in whichever alternative is active. -/
def InnerIt.pos : InnerIt → Nat
  | .pattern i => i
  | .inner i => i

/-- [range.join.with.iterator]/7,13,15 `visit([](auto& it){ … }, inner_it_)`
for an operation acting on the held position. -/
def InnerIt.visit (f : Nat → Nat) : InnerIt → InnerIt
  | .pattern i => .pattern (f i)
  | .inner i => .inner (f i)

/-- [range.join.with.iterator] `visit` preserves the active alternative. -/
theorem InnerIt.visit_index (f : Nat → Nat) (x : InnerIt) : (x.visit f).index = x.index := by
  cases x <;> rfl

/-- [range.join.with.iterator] Abstract state of *`iterator`*`<Const>`. A
value-initialized `variant` holds alternative 0. -/
structure Iter where
  /-- Whether *`parent_`* points to the view (`false`: `nullptr`). -/
  attached : Bool := false
  /-- *`outer_it_`* (meaningful only if *`Base`* is forward). -/
  outer : Nat := 0
  /-- *`inner_it_`*. -/
  innerIt : InnerIt := .pattern 0
  deriving Repr, DecidableEq

/-- [range.join.with.sentinel] Abstract state of *`sentinel`*`<Const>`:
*`end_`*. -/
structure Sentinel where
  end_ : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-! ## [range.join.with.iterator] members -/

/-- [range.join.with.iterator]/5 *`outer`*`()`: *`outer_it_`* if *`Base`*
models `forward_range`; otherwise `*`*`parent_`*`->`*`outer_it_`*. -/
def outerGet (c : Config) (it : Iter) (v : View α) : Option Nat :=
  if c.fwd then some it.outer else v.outerIt

/-- [range.join.with.iterator]/5 Assignment through the reference returned
by *`outer`*`()`. -/
def outerSet (c : Config) (o : Nat) (it : Iter) (v : View α) : Iter × View α :=
  if c.fwd then ({ it with outer := o }, v) else (it, { v with outerIt := some o })

/-- [range.join.with.iterator]/6 *`update-inner`*`()`: `*`*`outer`*`()` if
*`ref-is-glvalue`*; otherwise that range is stored into
*`parent_`*`->`*`inner_`* by *`emplace-deref`*. Dereferencing the outer
iterator at the end of the base is undefined. -/
def updateInner (c : Config) (it : Iter) (v : View α) : Option (List α × View α) :=
  match (outerGet c it v).bind (v.base[·]?) with
  | some r => some (r, if c.refGl then v else { v with inner := some r })
  | none => none

/-- [range.join.with.iterator]/7 *`get-inner`*`()`: `*`*`outer`*`()` if
*`ref-is-glvalue`*, otherwise `*`*`parent_`*`->`*`inner_`*. -/
def getInner (c : Config) (it : Iter) (v : View α) : Option (List α) :=
  if c.refGl then (outerGet c it v).bind (v.base[·]?) else v.inner

/-- [range.join.with.iterator]/8 The loop of *`satisfy`*`()` from the point
where *`inner_it_`* holds alternative 1 at the end of the inner range at
outer position `o`; the first argument is the list of outer elements after
`o`. One round: `++outer()`; if that is the end, reset *`inner_it_`* to
alternative 0 when *`ref-is-glvalue`* and stop; otherwise switch to the
beginning of the pattern and stop if the pattern is not empty; otherwise
switch to the beginning of the next inner range (via *`update-inner`*) and
stop if it is not empty. Returns the new *`outer`*`()`, *`inner_it_`* and
parent cache. -/
def satisfyGo (refGl : Bool) (pat : List α) :
    List (List α) → Nat → InnerIt → Option (List α) → Nat × InnerIt × Option (List α)
  | [], o, cur, cache => (o + 1, if refGl then .pattern 0 else cur, cache)
  | r :: rest, o, _, cache =>
    if pat.isEmpty then
      let cache' := if refGl then cache else some r
      if r.isEmpty then satisfyGo refGl pat rest (o + 1) (.inner 0) cache'
      else (o + 1, .inner 0, cache')
    else (o + 1, .pattern 0, cache)

/-- [range.join.with.iterator]/8 *`satisfy`*`()`. If *`inner_it_`* is not
at the end of the range it traverses, nothing happens. A pattern iterator at
the end of the pattern moves to the beginning of the inner range designated
by *`outer`*`()` and the loop continues from there. -/
def satisfy (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  if it.attached then
    match outerGet c it v with
    | none => none
    | some o =>
      let finish (cur : InnerIt) (v : View α) : Iter × View α :=
        let r := satisfyGo c.refGl v.pattern (v.base.drop (o + 1)) o cur v.inner
        outerSet c r.1 { it with innerIt := r.2.1 } { v with inner := r.2.2 }
      match it.innerIt with
      | .pattern i =>
        if i < v.pattern.length then some (it, v)
        else if i = v.pattern.length then
          match updateInner c it v with
          | some (r, v') =>
            if r.isEmpty then some (finish (.inner 0) v')
            else some ({ it with innerIt := .inner 0 }, v')
          | none => none
        else none
      | .inner i =>
        match getInner c it v with
        | some r =>
          if i < r.length then some (it, v)
          else if i = r.length ∧ o < v.base.length then some (finish (.inner i) v)
          else none
        | none => none
  else none

/-- [range.join.with.iterator]/9 The common tail of the two exposition-only
constructors: `if (outer() != ranges::end(parent_->base_)) {
inner_it_.emplace<1>(ranges::begin(update-inner())); satisfy(); }`. -/
def Iter.ctorTail (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  match outerGet c it v with
  | none => none
  | some o =>
    if o < v.base.length then
      match updateInner c it v with
      | some (_, v') => satisfy c { it with innerIt := .inner 0 } v'
      | none => none
    else if o = v.base.length then some (it, v)
    else none

/-- [range.join.with.iterator]/9 *`iterator`*`(Parent& parent, OuterIter
outer) requires forward_range<Base>`: initializes *`parent_`* and
*`outer_it_`*, then runs the common tail. -/
def Iter.ctorOuter (c : Config) (v : View α) (outer : Nat) : Option (Iter × View α) :=
  Iter.ctorTail c { attached := true, outer := outer } v

/-- [range.join.with.iterator]/9 *`iterator`*`(Parent& parent)
requires (!forward_range<Base>)`: initializes *`parent_`*, then runs the
common tail. -/
def Iter.ctorParent (c : Config) (v : View α) : Option (Iter × View α) :=
  Iter.ctorTail c { attached := true } v

/-- [range.join.with.iterator]/10 *`iterator`*`(`*`iterator`*`<!Const> i)`:
initializes *`outer_it_`* and *`parent_`* from `i`'s, then emplaces into
*`inner_it_`* the alternative that `i.inner_it_` holds, with its value. -/
def Iter.ctorConvert (i : Iter) : Iter :=
  { attached := i.attached, outer := i.outer,
    innerIt := match i.innerIt with
      | .pattern k => .pattern k
      | .inner k => .inner k }

/-- [range.join.with.iterator]/10 The converting constructor preserves the
abstract state; in particular the active alternative. -/
theorem Iter.ctorConvert_eq (i : Iter) : Iter.ctorConvert i = i := by
  obtain ⟨a, o, x⟩ := i
  cases x <;> rfl

/-- [range.join.with.iterator]/12 `operator*`: `visit([](auto& it) ->
reference { return *it; }, inner_it_)`: the pattern element or the inner
range element designated. -/
def deref (c : Config) (it : Iter) (v : View α) : Option α :=
  if it.attached then
    match it.innerIt with
    | .pattern i => v.pattern[i]?
    | .inner i => (getInner c it v).bind (·[i]?)
  else none

/-- [range.join.with.iterator]/13 `operator++()`:
`visit([](auto& it){ ++it; }, inner_it_); satisfy(); return *this;`.
Incrementing a non-dereferenceable iterator is undefined. -/
def incr (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  match deref c it v with
  | some _ => satisfy c { it with innerIt := it.innerIt.visit (· + 1) } v
  | none => none

/-- [range.join.with.iterator]/14 `operator++(int)` (the `void` overload):
equivalent to `++*this`. -/
def postIncrVoid (c : Config) (it : Iter) (v : View α) : Option (Iter × View α) :=
  incr c it v

/-- [range.join.with.iterator] synopsis: the defaulted `iterator
operator++(int)`: returns the old value and increments. -/
def postIncr (c : Config) (it : Iter) (v : View α) : Option (Iter × Iter × View α) :=
  (incr c it v).map fun r => (it, r.1, r.2)

/-- [range.join.with.iterator]/15 The `while (true)` loop of `operator--`:
a pattern iterator at the beginning of the pattern moves to the end of the
previous inner range (`*--outer_it_`); an inner iterator at the beginning of
its range moves to the end of the pattern; otherwise the loop exits.
Decrementing *`outer_it_`* at the beginning of the base is undefined. -/
def decrGo (base : List (List α)) (pat : List α) : Nat → InnerIt → Option (Nat × InnerIt)
  | o, .pattern (i + 1) => some (o, .pattern (i + 1))
  | o, .inner (i + 1) => some (o, .inner (i + 1))
  | 0, .pattern 0 => none
  | o + 1, .pattern 0 =>
    match base[o]? with
    | some r => decrGo base pat o (.inner r.length)
    | none => none
  | 0, .inner 0 => if pat.isEmpty then none else some (0, .pattern pat.length)
  | o + 1, .inner 0 =>
    if pat.isEmpty then
      match base[o]? with
      | some r => decrGo base pat o (.inner r.length)
      | none => none
    else some (o + 1, .pattern pat.length)

/-- [range.join.with.iterator]/15 `operator--()` (requires
*`ref-is-glvalue`* and bidirectional ranges, so *`outer_it_`* is a member and
no cache is involved): if at the end of the base, step to the end of the
last inner range; run the loop; then decrement the held iterator. -/
def decr (it : Iter) (v : View α) : Option Iter :=
  if it.attached then
    let start : Option (Nat × InnerIt) :=
      if it.outer = v.base.length then
        match it.outer with
        | 0 => none
        | o + 1 => (v.base[o]?).map fun r => (o, .inner r.length)
      else some (it.outer, it.innerIt)
    match start with
    | some (o, x) =>
      match decrGo v.base v.pattern o x with
      | some (o', x') => some { it with outer := o', innerIt := x'.visit (· - 1) }
      | none => none
    | none => none
  else none

/-- [range.join.with.iterator] synopsis: the defaulted `iterator
operator--(int)`. -/
def postDecr (it : Iter) (v : View α) : Option (Iter × Iter) :=
  (decr it v).map fun r => (it, r)

/-- [range.join.with.iterator]/16 `operator==(x, y)`:
`x.outer_it_ == y.outer_it_ && x.inner_it_ == y.inner_it_` (variants compare
equal iff they hold the same alternative with equal values). -/
def Iter.eq (x y : Iter) : Bool := x.outer == y.outer && x.innerIt == y.innerIt

/-- [range.join.with.iterator] synopsis: `iter_move(x)` returns
`visit<rvalue_reference>(ranges::iter_move, x.inner_it_)`; in the value
model, the element denoted. -/
def iterMove (c : Config) (it : Iter) (v : View α) : Option α := deref c it v

/-- [range.join.with.iterator] synopsis: storing a value through the
iterator's reference: into the pattern for alternative 0; into the inner
range (in the base when *`ref-is-glvalue`*, otherwise in the parent's cached
inner range) for alternative 1. -/
def assignThrough (c : Config) (it : Iter) (v : View α) (a : α) : Option (View α) :=
  match it.innerIt with
  | .pattern i => some { v with pattern := v.pattern.set i a }
  | .inner i =>
    if c.refGl then
      (outerGet c it v).map fun o => { v with base := v.base.modify o (·.set i a) }
    else some { v with inner := v.inner.map (·.set i a) }

/-- [range.join.with.iterator] synopsis: `iter_swap(x, y)` is
`visit(ranges::iter_swap, x.inner_it_, y.inner_it_)`: the two denoted
elements, each in the pattern or in an inner range, are exchanged. -/
def iterSwap (c : Config) (x y : Iter) (v : View α) : Option (View α) :=
  match deref c x v, deref c y v with
  | some a, some b => (assignThrough c x v b).bind fun v' => assignThrough c y v' a
  | _, _ => none

/-! ## [range.join.with.sentinel] members -/

/-- [range.join.with.sentinel]/1 *`sentinel`*`(Parent& parent)`: initializes
*`end_`* with `ranges::end(parent.base_)`. -/
def Sentinel.ctor (v : View α) : Sentinel := ⟨v.base.length⟩

/-- [range.join.with.sentinel]/2 *`sentinel`*`(`*`sentinel`*`<!Const> s)`:
initializes *`end_`* with `std::move(s.end_)`. -/
def Sentinel.ctorConvert (s : Sentinel) : Sentinel := ⟨s.end_⟩

/-- [range.join.with.sentinel]/3 `operator==(x, y)`: `x.outer() == y.end_`. -/
def eqSentinel (c : Config) (it : Iter) (v : View α) (s : Sentinel) : Option Bool :=
  (outerGet c it v).map (· == s.end_)

/-! ## [range.join.with.view] `begin` and `end` -/

/-- [range.join.with.view] synopsis, `begin()`: if `forward_range<V>`,
*`iterator`*`{*this, ranges::begin(base_)}`; otherwise set *`outer_it_`* to
`ranges::begin(base_)` and return *`iterator`*`<false>{*this}`. -/
def View.begin (c : Config) (v : View α) : Option (Iter × View α) :=
  if c.fwd then Iter.ctorOuter c v 0
  else Iter.ctorParent c { v with outerIt := some 0 }

/-- [range.join.with.view] synopsis, `end()` in the branch returning
*`iterator`*`{*this, ranges::end(base_)}`. -/
def View.endIter (c : Config) (v : View α) : Option (Iter × View α) :=
  Iter.ctorOuter c v v.base.length

/-- [range.join.with.view] synopsis, `end()` in the branch returning
*`sentinel`*`{*this}`. -/
def View.endSentinel (v : View α) : Sentinel := Sentinel.ctor v

/-- [range.join.with.view] The `end()` iterator of a common
`join_with_view` is at the end of the base with a value-initialized
*`inner_it_`*, and compares equal to the sentinel. -/
theorem endIter_spec (v : View α) :
    v.endIter ⟨true, true⟩ = some (⟨true, v.base.length, .pattern 0⟩, v) ∧
      eqSentinel ⟨true, true⟩ ⟨true, v.base.length, .pattern 0⟩ v (Sentinel.ctor v) =
        some true := by
  simp [View.endIter, Iter.ctorOuter, Iter.ctorTail, outerGet, eqSentinel, Sentinel.ctor]

/-! ## Iteration -/

/-- [range.join.with.overview]/1 The elements obtained by the loop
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

/-- [range.join.with.overview]/1 The sequence of elements of a
`join_with_view`: iterate from `begin()` to `end()`. The fuel bounds the
number of elements: all inner elements plus one pattern per inner range. -/
def toList (c : Config) (v : View α) : Option (List α) :=
  match v.begin c with
  | some r =>
    drain c (Sentinel.ctor v) (v.base.flatten.length + v.base.length * v.pattern.length) r.1 r.2
  | none => none

/-- [range.join.with.overview]/1 What the draft says the view is: the
flattened base with every element of the delimiter inserted between
consecutive elements of the base. -/
def spec (base : List (List α)) (pattern : List α) : List α :=
  match base with
  | [] => []
  | [r] => r
  | r :: rest@(_ :: _) => r ++ pattern ++ spec rest pattern

/-- [range.join.with.overview]/2 `views::join_with(E, F)` with a range
delimiter, semantically. -/
def viewsJoinWith (e : List (List α)) (f : List α) : View α := View.ctor e f

/-- [range.join.with.overview]/2 `views::join_with(E, F)` with a
single-element delimiter (second deduction guide), semantically. -/
def viewsJoinWithElement (e : List (List α)) (f : α) : View α := View.ctorElement e f

/-! ### Examples -/

/-- [range.join.with.overview]/3 (example) `vector<string> vs = {"the",
"quick", "brown", "fox"}`. -/
def exampleBase : List (List Char) := ["the", "quick", "brown", "fox"].map String.toList

/-- [range.join.with.overview]/3 All four configurations and the
specification agree on a test input. -/
def agrees [DecidableEq α] (base : List (List α)) (pat : List α) : Bool :=
  [(true, true), (true, false), (false, true), (false, false)].all fun (f, g) =>
    toList ⟨f, g⟩ (viewsJoinWith base pat) == some (spec base pat)

-- [range.join.with.overview]/3: prints `the-quick-brown-fox`.
#guard toList ⟨true, true⟩ (viewsJoinWithElement exampleBase '-') ==
  some "the-quick-brown-fox".toList
#guard spec exampleBase ['-'] == "the-quick-brown-fox".toList
#guard agrees exampleBase ['-']
#guard agrees exampleBase ", ".toList
-- Empty pattern, empty inner ranges, both.
#guard agrees exampleBase []
#guard agrees [[], [1, 2], [], [], [3], []] [0]
#guard agrees [[], [1, 2], [], [], [3], []] []
#guard agrees [[], [1, 2], [], [], [3], []] [7, 8]
#guard agrees ([] : List (List Nat)) [7]
#guard agrees [[], ([] : List Nat)] [7]
#guard agrees [[], ([] : List Nat)] []
#guard toList ⟨true, true⟩ (viewsJoinWith [[], [1, 2], [], [3], []] [0]) ==
  some [0, 1, 2, 0, 0, 3, 0]
-- `begin()` of a view whose first inner range is empty starts in the pattern.
#guard ((viewsJoinWith [[], [1]] [0]).begin ⟨true, true⟩).map (·.1) ==
  some { attached := true, outer := 1, innerIt := .pattern 0 }
-- `operator--` from `end()`, through the pattern, into the previous range.
#guard decr { attached := true, outer := 2, innerIt := .pattern 0 } (viewsJoinWith [[1, 2], [3]] [0]) ==
  some { attached := true, outer := 1, innerIt := .inner 0 }
#guard decr { attached := true, outer := 1, innerIt := .inner 0 } (viewsJoinWith [[1, 2], [3]] [0]) ==
  some { attached := true, outer := 1, innerIt := .pattern 0 }
#guard decr { attached := true, outer := 1, innerIt := .pattern 0 } (viewsJoinWith [[1, 2], [3]] [0]) ==
  some { attached := true, outer := 0, innerIt := .inner 1 }
-- Decrementing `begin()` with an empty pattern evaluates `--outer_it_` at
-- the beginning of the base: undefined.
#guard behaviorOf (decr { attached := true, outer := 0, innerIt := .inner 0 }
  (viewsJoinWith [[1, 2]] [])) == .undefined
-- Dereferencing / incrementing the end iterator is undefined.
#guard behaviorOf (incr ⟨true, true⟩ { attached := true, outer := 1, innerIt := .pattern 0 }
  (viewsJoinWith [[1, 2]] [0])) == .undefined
-- `iter_swap` between a pattern element and an inner element.
#guard (iterSwap ⟨true, true⟩ { attached := true, outer := 1, innerIt := .pattern 0 }
    { attached := true, outer := 0, innerIt := .inner 1 } (viewsJoinWith [[1, 2], [3]] [0])).map
      (fun v => (v.base, v.pattern)) == some ([[1, 0], [3]], [2])

end JoinWith
end CppStd.Ranges.Part04
