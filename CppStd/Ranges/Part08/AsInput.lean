import CppStd.Ranges.Part08.Basic

/-!
# [range.as.input] As input view

Abstract state: `as_input_view<V>` holds the underlying sequence `base_`;
its iterator holds the underlying iterator `current_` (an offset) and the
sentinel is the underlying sentinel (an offset).
-/

namespace CppStd.Ranges.Part08

/-- [range.as.input.view] synopsis: the exposition-only member
`V base_ = V()`. -/
structure AsInputView (α : Type) where
  base : List α := []
  deriving Repr, DecidableEq

/-- [range.as.input.iterator] synopsis: the exposition-only member
`iterator_t<Base> current_ = iterator_t<Base>()`. -/
structure AsInputIterator where
  current : Int := 0
  deriving Repr, DecidableEq, Inhabited

/-- [range.as.input.overview]/2: what `views::as_input(E)` is
expression-equivalent to. -/
inductive AsInputCall where
  /-- `views::all(E)`. -/
  | viewsAll
  /-- `as_input_view(E)`. -/
  | asInputView
  deriving Repr, DecidableEq

/-- [range.as.input.overview]/2: `views::as_input(E)` is `views::all(E)` if
`T = decltype((E))` models `input_range`, does not satisfy `common_range`,
and does not satisfy `forward_range`; otherwise `as_input_view(E)`. -/
def viewsAsInput (T : RangeConcepts) : AsInputCall :=
  if T.input && !T.common && !T.forward then .viewsAll else .asInputView

/-- [range.as.input.overview]/1: the concepts of the range that
`as_input_view` presents over an underlying range `V`: input-only
(`iterator_concept = input_iterator_tag`, [range.as.input.iterator]) and
non-common (`end()` returns the underlying sentinel, whose type differs from
`iterator`); sizedness is forwarded ([range.as.input.view]/5–6). -/
def asInputConcepts (V : RangeConcepts) : RangeConcepts :=
  { input := true
    sized := V.sized
    approximatelySized := V.approximatelySized
    sizedSentinel := V.sizedSentinel
    indirectlySwappable := V.indirectlySwappable
    iterDefaultInitializable := V.iterDefaultInitializable
    nothrowIterMove := V.nothrowIterMove
    nothrowIterSwap := V.nothrowIterSwap
    nothrowMoveConstructibleRvalueRef := V.nothrowMoveConstructibleRvalueRef
    category := .input }

/-- [range.as.input.overview]/1: the presented range is input-only and
non-common. -/
theorem asInputConcepts_inputOnly (V : RangeConcepts) :
    (asInputConcepts V).input = true ∧ (asInputConcepts V).forward = false ∧
      (asInputConcepts V).bidirectional = false ∧ (asInputConcepts V).randomAccess = false ∧
      (asInputConcepts V).common = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [range.as.input.overview]/2: `views::as_input` applied to a range that
`as_input_view` produced is just `views::all` (the adaptor is idempotent). -/
theorem viewsAsInput_asInputConcepts (V : RangeConcepts) :
    viewsAsInput (asInputConcepts V) = .viewsAll := rfl

/-- [range.as.input.overview]/2: `views::all(E)` is chosen only for ranges
that are already input-only and non-common. -/
theorem viewsAsInput_eq_viewsAll_iff (T : RangeConcepts) :
    viewsAsInput T = .viewsAll ↔ T.input = true ∧ T.common = false ∧ T.forward = false := by
  unfold viewsAsInput
  cases T.input <;> cases T.common <;> cases T.forward <;> simp

namespace AsInputView

variable {α : Type}

/-- [range.as.input.view]/1 *Effects*: initializes `base_` with
`std::move(base)`. -/
def ctor (base : List α) : AsInputView α := ⟨base⟩

/-- [range.as.input.view] synopsis: `base()` returns `base_` (copy for
`const &`, move for `&&`). -/
def getBase (v : AsInputView α) : List α := v.base

/-- [range.as.input.view]/2 *Effects* of `begin()`:
`return iterator<false>(ranges::begin(base_));`;
/3 (`const`): `return iterator<true>(ranges::begin(base_));`. -/
def begin (_v : AsInputView α) : AsInputIterator := ⟨0⟩

/-- [range.as.input.view]/4 *Effects* of `end()` (both overloads):
`return ranges::end(base_);` — the underlying sentinel. -/
def end_ (v : AsInputView α) : Int := v.base.length

/-- [range.as.input.view]/5 *Effects* of `size()`:
`return ranges::size(base_);`. -/
def size (v : AsInputView α) : Nat := v.base.length

/-- [range.as.input.view]/6 *Effects* of `reserve_hint()`:
`return ranges::reserve_hint(base_);` — `hint` is the value of
`ranges::reserve_hint` for the underlying range ([range.prim.size.hint]). -/
def reserveHint (_v : AsInputView α) (hint : Nat) : Nat := hint

/-- [range.as.input.view]/5–6, [range.prim.size.hint]: for a sized
underlying range the two agree. -/
theorem reserveHint_of_sized (v : AsInputView α) : v.reserveHint v.base.length = v.size := rfl

/-- [range.as.input.view] synopsis: members with a *requires-clause*. -/
inductive Member where
  | defaultCtor | baseConstRef | baseRvalue
  | beginNonConst | beginConst | endNonConst | endConst
  | sizeNonConst | sizeConst | reserveHintNonConst | reserveHintConst
  deriving Repr, DecidableEq

/-- [range.as.input.view] synopsis: the *requires-clause* of each member. -/
def Member.available (V : ViewType) : Member → Bool
  | .defaultCtor => V.defaultInitializable
  | .baseConstRef => V.copyConstructible
  | .baseRvalue => true
  | .beginNonConst | .endNonConst => !V.simple
  | .beginConst | .endConst => V.const?.isSome
  | .sizeNonConst => V.nonConst.sized
  | .sizeConst => (V.const?.map (·.sized)).getD false
  | .reserveHintNonConst => V.nonConst.approximatelySized
  | .reserveHintConst => (V.const?.map (·.approximatelySized)).getD false

/-- [range.as.input.view]/2–3: the `Const` argument of the iterator type
returned by each `begin()` overload. -/
def beginConstArg : Member → Option Bool
  | .beginNonConst => some false
  | .beginConst => some true
  | _ => none

/-- [range.as.input.view] synopsis:
`template<input_range V> requires view<V>`. -/
def classConstraints (V : ViewType) (isView : Bool) : Bool := V.nonConst.input && isView

/-- [range.as.input.view] synopsis: the deduction guide
`as_input_view(R&&) -> as_input_view<views::all_t<R>>`. -/
def deductionGuide (isView isLvalue : Bool) : AllT := allT isView isLvalue

end AsInputView

namespace AsInputIterator

variable {α : Type}

/-- [range.as.input.iterator]/1 *Effects* of the exposition-only
constructor: initializes `current_` with `std::move(current)`. -/
def ofCurrent (current : Int) : AsInputIterator := ⟨current⟩

/-- [range.as.input.iterator]/2 *Effects* of the converting constructor
`iterator(iterator<!Const> i)`: initializes `current_` with
`std::move(i.current_)`. -/
def ofNonConst (i : AsInputIterator) : AsInputIterator := ⟨i.current⟩

/-- [range.as.input.iterator] synopsis: the converting constructor requires
`Const && convertible_to<iterator_t<V>, iterator_t<Base>>`. -/
def ofNonConstAvailable (Const : Bool) (V : ViewType) : Bool :=
  Const && V.iterConvertibleToConst

/-- [range.as.input.iterator] synopsis: the default constructor requires
`default_initializable<iterator_t<Base>>`; `none` if `Base` is not a
range. -/
def defaultCtorAvailable (Const : Bool) (V : ViewType) : Option Bool :=
  (V.maybeConst Const).map (·.iterDefaultInitializable)

/-- [range.as.input.iterator]/3–4 *Returns* of `base()`:
`std::move(current_)` (`&&`) / `current_` (`const &`). -/
def base (i : AsInputIterator) : Int := i.current

/-- [range.as.input.iterator] synopsis:
`using iterator_concept = input_iterator_tag;`. -/
def iteratorConcept : IteratorTag := .input

/-- [range.as.input.iterator] synopsis: `operator*() const { return
*current_; }`. -/
def deref (b : List α) (i : AsInputIterator) : Option α := derefAt b i.current

/-- [range.as.input.iterator]/5 *Effects* of `operator++()`:
`++current_; return *this;`.  /6: `operator++(int)` is `++*this;`. -/
def inc (i : AsInputIterator) : AsInputIterator := ⟨advance i.current 1⟩

/-- [range.as.input.iterator]/7 *Returns* of `x == y`
(`y : sentinel_t<Base>`): `x.current_ == y`. -/
def eqSentinel (x : AsInputIterator) (y : Int) : Bool := x.current == y

/-- [range.as.input.iterator]/8 *Returns* of `y - x` (sentinel minus
iterator): `y - x.current_`. -/
def sentinelMinus (y : Int) (x : AsInputIterator) : Int := y - x.current

/-- [range.as.input.iterator]/9 *Returns* of `x - y` (iterator minus
sentinel): `x.current_ - y`. -/
def minusSentinel (x : AsInputIterator) (y : Int) : Int := x.current - y

/-- [range.as.input.iterator] synopsis: both `operator-` overloads require
`sized_sentinel_for<sentinel_t<Base>, iterator_t<Base>>`. -/
def minusAvailable (Base : RangeConcepts) : Bool := Base.sizedSentinel

/-- [range.as.input.iterator]/10 *Effects* of `iter_move(i)`:
`return ranges::iter_move(i.current_);`. -/
def iterMove (b : List α) (i : AsInputIterator) : Option α := derefAt b i.current

/-- [range.as.input.iterator] synopsis: `iter_move` is
`noexcept(noexcept(ranges::iter_move(i.current_)))`. -/
def iterMoveNoexcept (Base : RangeConcepts) : Bool := Base.nothrowIterMove

/-- [range.as.input.iterator]/11 *Effects* of `iter_swap(x, y)`:
`ranges::iter_swap(x.current_, y.current_);`. -/
def iterSwap (b : List α) (x y : AsInputIterator) : Option (List α) :=
  iterSwapAt b x.current y.current

/-- [range.as.input.iterator] synopsis: `iter_swap` is
`noexcept(noexcept(ranges::iter_swap(x.current_, y.current_)))`. -/
def iterSwapNoexcept (Base : RangeConcepts) : Bool := Base.nothrowIterSwap

/-- [range.as.input.iterator] synopsis: `iter_swap` requires
`indirectly_swappable<iterator_t<Base>>`. -/
def iterSwapAvailable (Base : RangeConcepts) : Bool := Base.indirectlySwappable

/-- [range.as.input.iterator] synopsis: `difference_type`, `value_type`,
`iterator_concept`; the iterator is move-only. -/
structure AssociatedTypes where
  differenceType : QualType
  valueType : QualType
  iteratorConcept : IteratorTag
  copyable : Bool

/-- [range.as.input.iterator] synopsis: the associated types in terms of
`range_difference_t<Base>` and `range_value_t<Base>`. -/
def associatedTypes (rangeDifferenceT rangeValueT : QualType) : AssociatedTypes :=
  { differenceType := rangeDifferenceT, valueType := rangeValueT,
    iteratorConcept := iteratorConcept, copyable := false }

/-- [range.as.input.iterator]/8–9: the two differences are opposite. -/
theorem minus_antisymm (x : AsInputIterator) (y : Int) :
    minusSentinel x y = -sentinelMinus y x := by
  simp only [minusSentinel, sentinelMinus]; omega

/-- [range.as.input.iterator]/7, /9: equality with the sentinel iff the
difference is zero. -/
theorem eqSentinel_iff (x : AsInputIterator) (y : Int) :
    eqSentinel x y = true ↔ minusSentinel x y = 0 := by
  simp only [eqSentinel, minusSentinel, beq_iff_eq]; omega

/-- [range.as.input.iterator]/5, /8: incrementing moves one step closer to
the sentinel. -/
theorem sentinelMinus_inc (x : AsInputIterator) (y : Int) :
    sentinelMinus y x.inc = sentinelMinus y x - 1 := by
  simp only [sentinelMinus, inc, advance]; omega

end AsInputIterator

namespace AsInputView

variable {α : Type}

/-- [range.as.input.overview]/1: the elements presented from `it` on. -/
def elementsFrom (v : AsInputView α) : Nat → AsInputIterator → List α
  | 0, _ => []
  | fuel + 1, it =>
    if it.eqSentinel v.end_ then []
    else match it.deref v.base with
      | some a => a :: elementsFrom v fuel it.inc
      | none => []

/-- [range.as.input.overview]/1: the view of the underlying sequence. -/
def toList (v : AsInputView α) : List α := v.elementsFrom v.size v.begin

private theorem elementsFrom_drop (v : AsInputView α) (fuel k : Nat)
    (h : k + fuel = v.base.length) :
    v.elementsFrom fuel ⟨k⟩ = v.base.drop k := by
  induction fuel generalizing k with
  | zero =>
    have : v.base.length ≤ k := by omega
    simp [elementsFrom, List.drop_eq_nil_of_le this]
  | succ n ih =>
    have hk : k < v.base.length := by omega
    have hne : ((k : Int) == (v.base.length : Int)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    have hd : derefAt v.base (k : Int) = some v.base[k] := by
      unfold derefAt
      have h0 : (0 : Int) ≤ (k : Int) := by omega
      simp only [h0, ite_true, Int.toNat_natCast]
      exact List.getElem?_eq_getElem hk
    have hinc : (AsInputIterator.mk k).inc = ⟨((k + 1 : Nat) : Int)⟩ := by
      simp [AsInputIterator.inc, advance]
    simp only [elementsFrom, AsInputIterator.eqSentinel, end_, hne, AsInputIterator.deref, hd,
      hinc]
    rw [ih (k + 1) (by omega)]
    exact (List.drop_eq_getElem_cons hk).symm

/-- [range.as.input.overview]/1: `as_input_view` presents exactly the
underlying sequence. -/
theorem toList_eq (v : AsInputView α) : v.toList = v.base := by
  have := elementsFrom_drop v v.base.length 0 (by simp)
  simpa [toList, size, begin] using this

end AsInputView

/-! ## Checks -/

section Examples

#guard (AsInputView.ctor [1, 2, 3]).toList == [1, 2, 3]
#guard (AsInputView.ctor [1, 2, 3]).size == 3
#guard (AsInputView.ctor [1, 2, 3]).end_ == 3
#guard AsInputIterator.sentinelMinus 3 ⟨1⟩ == 2
#guard AsInputIterator.minusSentinel ⟨1⟩ 3 == -2
#guard AsInputIterator.iterSwap [1, 2, 3] ⟨0⟩ ⟨2⟩ == some [3, 2, 1]
-- [range.as.input.overview]/2.
#guard viewsAsInput { input := true } == .viewsAll
#guard viewsAsInput { input := true, common := true } == .asInputView
#guard viewsAsInput { input := true, forward := true } == .asInputView
#guard viewsAsInput { input := true, forward := true, randomAccess := true, common := true }
  == .asInputView

end Examples

end CppStd.Ranges.Part08
