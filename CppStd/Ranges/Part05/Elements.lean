import CppStd.Ranges.Part05.Model

/-!
# [range.elements] Elements view
-/

namespace CppStd.Ranges.Part05

/-! ## [range.elements.overview] Overview -/

/-- Tuple-like values are modeled as lists; `std::get<N>(t)` is the `N`-th
component. -/
abbrev Tuple (α : Type) := List α

/-- The `N`-th component of a tuple-like value (`none` when out of range). -/
def Tuple.get (t : Tuple α) (N : Nat) : Option α := t[N]?

/-- [range.elements.overview]/1: the elements presented by
`elements_view<V, N>`: the `N`-th component of every value of the base. -/
def elemsOf (base : Under (Tuple α)) (N : Nat) : List α :=
  base.elems.flatMap (fun t => (t[N]?).toList)

/-- [range.elements.overview]/2: `views::elements<N>(E)` is expression-equivalent
to `elements_view<views::all_t<decltype((E))>, N>{E}`. -/
structure ElementsView (α : Type) where
  /-- `base_` -/
  base : Under (Tuple α)
  /-- `N` -/
  N : Nat

/-- The elements presented by an `elements_view`. -/
def ElementsView.elems (v : ElementsView α) : List α := elemsOf v.base v.N

/-- [range.elements.overview]/2 (example): the map `{{"Lovelace", 1815}, ...}`
modeled as a list of pairs. -/
def historicalFigures : List (Tuple String) :=
  [["Lovelace", "1815"], ["Turing", "1912"], ["Babbage", "1791"], ["Hamilton", "1936"]]

/-- The map iterates in key order. -/
def historicalFiguresSorted : List (Tuple String) :=
  [["Babbage", "1791"], ["Hamilton", "1936"], ["Lovelace", "1815"], ["Turing", "1912"]]

/-- [range.elements.overview]/2 (example): `views::elements<0>` yields the names
in the order `Babbage Hamilton Lovelace Turing` of the (sorted) map. -/
theorem elements_example_names :
    elemsOf (⟨historicalFiguresSorted⟩ : Under (Tuple String)) 0 = ["Babbage", "Hamilton", "Lovelace", "Turing"] := by
  decide

/-- [range.elements.overview]/2 (example): `views::elements<1>` yields the
years `1791 1936 1815 1912`. -/
theorem elements_example_years :
    elemsOf (⟨historicalFiguresSorted⟩ : Under (Tuple String)) 1 = ["1791", "1936", "1815", "1912"] := by
  decide

/-- [range.elements.overview]/3: `keys_view<R>` is an alias for
`elements_view<R, 0>`. -/
abbrev KeysView (α : Type) := ElementsView α

theorem keysView_eq (v : ElementsView α) (h : v.N = 0) : v.elems = elemsOf v.base 0 := by
  simp [ElementsView.elems, h]

/-- [range.elements.overview]/4: `values_view<R>` is an alias for
`elements_view<R, 1>`. -/
abbrev ValuesView (α : Type) := ElementsView α

theorem valuesView_eq (v : ElementsView α) (h : v.N = 1) : v.elems = elemsOf v.base 1 := by
  simp [ElementsView.elems, h]

/-- [range.elements.overview]/4 (example): the number of values satisfying a
predicate, `ranges::count_if(historical_figures | views::values, is_even)`,
here with years as natural numbers. -/
theorem values_example_count :
    ((elemsOf (⟨[[1815, 1815], [1912, 1912], [1791, 1791], [1936, 1936]]⟩ : Under (Tuple Nat)) 1).filter
        (fun x => x % 2 == 0)).length = 2 := by
  decide

/-! ## [range.elements.view] Class template `elements_view` -/

/-- [range.elements.view]/1: exposition-only concept `has-tuple-element<T, N>`:
`T` is tuple-like, `N < tuple_size_v<T>` and `std::get<N>(t)` is convertible
to `const tuple_element_t<N, T>&`. -/
def hasTupleElement (t : Tuple α) (N : Nat) : Prop := N < t.length

/-- [range.elements.view]/1: exposition-only concept `returnable-element<T, N>`:
`is_reference_v<T> || move_constructible<tuple_element_t<N, T>>`; whether
`range_reference_t<V>` is a reference and whether the `N`-th component is
move constructible are parameters of the adapted view. -/
def returnableElement (isReference : Bool) (moveConstructible : Prop) : Prop :=
  isReference = true ∨ moveConstructible

/-- `returnable-element` holds for a reference regardless of the component. -/
theorem returnableElement_of_reference (isReference : Bool) (mc : Prop) (h : isReference = true) :
    returnableElement isReference mc := Or.inl h

/-- `returnable-element` holds when the component is move constructible. -/
theorem returnableElement_of_moveConstructible (isReference : Bool) (mc : Prop) (h : mc) :
    returnableElement isReference mc := Or.inr h

/-- [range.elements.view]/1: the constraints on `V` and `N`: `V` is an input
view, `range_value_t<V>` and `remove_reference_t<range_reference_t<V>>` have a
tuple element `N`, and `range_reference_t<V>` has a returnable element. -/
structure ElementsViewConstraints (α : Type) where
  /-- `V` models `input_range`. -/
  input : Bool
  /-- `has-tuple-element<range_value_t<V>, N>` for every value of `V`. -/
  valueHas : Prop
  /-- `has-tuple-element<remove_reference_t<range_reference_t<V>>, N>`. -/
  refHas : Prop
  /-- `returnable-element<range_reference_t<V>, N>`. -/
  returnable : Prop

/-- [range.elements.view]/1: an `elements_view` is valid when every value of its
base has a tuple element `N`. -/
def ElementsView.valid (v : ElementsView α) : Prop := ∀ t ∈ v.base.elems, hasTupleElement t v.N

/-- [range.elements.view]/1: `elements_view::size()` returns `ranges::size(base_)`. -/
def ElementsView.size (v : ElementsView α) : Nat := v.base.size

/-- [range.elements.view]/1: `elements_view::reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def ElementsView.reserveHint (v : ElementsView α) : Nat := v.base.reserveHint

/-- [range.elements.view]/1: `begin()` returns `iterator<Const>(ranges::begin(base_))`. -/
def ElementsView.begin' (v : ElementsView α) : Nat := v.base.begin

/-- [range.elements.view]/1: `end()` returns `sentinel<Const>(ranges::end(base_))`
when `V` is not a common range, and `iterator<Const>(ranges::end(base_))` when
`V` is a common range. -/
inductive ElementsEnd (α : Type) where
  /-- `iterator<Const>{ranges::end(base_)}` -/
  | iterator (p : Nat)
  /-- `sentinel<Const>(ranges::end(base_))` -/
  | sentinel (p : Nat)
  deriving Repr

/-- [range.elements.view]/1: `end()` by commonness of `V`. -/
def ElementsView.end' (v : ElementsView α) (common : Bool) : ElementsEnd α :=
  if common then .iterator v.base.endPos else .sentinel v.base.endPos

/-- [range.elements.view]/2: `elements_view(V base)` initializes `base_` with
`std::move(base)`. -/
theorem ElementsView.mk_eq (u : Under (Tuple α)) (N : Nat) : (⟨u, N⟩ : ElementsView α).base = u := rfl

/-- [range.elements.view]/1: `size()` is the number of tuples of the base. -/
theorem ElementsView.size_eq (v : ElementsView α) : v.size = v.base.elems.length := rfl

/-- Each tuple with an `N`-th component contributes exactly one element. -/
theorem elemsOf_length (l : List (Tuple α)) (N : Nat) (h : ∀ t ∈ l, N < t.length) :
    (l.flatMap (fun t => (t[N]?).toList)).length = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
      rw [List.flatMap_cons, List.length_append,
        ih (fun t' ht => h t' (List.mem_cons_of_mem _ ht))]
      rw [List.getElem?_eq_getElem (h t List.mem_cons_self), Option.toList_some,
        List.length_singleton, List.length_cons]
      omega

/-- [range.elements.view]/1: for a valid view every tuple contributes exactly one
element, so `size()` is the number of presented elements. -/
theorem ElementsView.elems_length (v : ElementsView α) (h : v.valid) : v.elems.length = v.size := by
  simp only [elems, elemsOf, size, Under.size]
  exact elemsOf_length _ _ h

/-! ## [range.elements.iterator] Class template `elements_view::iterator` -/

/-- [range.elements.iterator]/1: `elements_view::iterator<Const>` holds
`current_`, an iterator of `Base`. -/
structure ElementsIter (α : Type) where
  /-- `current_` -/
  current : Nat
  deriving Repr

/-- [range.elements.iterator]/2: `iterator_concept` is `random_access_iterator_tag`,
`bidirectional_iterator_tag`, `forward_iterator_tag` or `input_iterator_tag`
according as `Base` models the corresponding range concept. -/
def ElementsIter.iteratorConcept (baseFacts : RangeFacts) : IteratorTag :=
  if baseFacts.randomAccess then .randomAccess
  else if baseFacts.bidirectional then .bidirectional
  else if baseFacts.forward then .forward
  else .input

/-- [range.elements.iterator]/3: `iterator_category` is declared if and only if
`Base` models `forward_range`; then it is `input_iterator_tag` when
`std::get<N>(*current_)` is an rvalue, `random_access_iterator_tag` when the
base category derives from it, and the base category otherwise. -/
def ElementsIter.iteratorCategory (baseFacts : RangeFacts) (baseCategory : IteratorTag)
    (rvalue : Bool) : Option IteratorTag :=
  if baseFacts.forward then
    some (if rvalue then .input
      else if IteratorTag.derivedFrom baseCategory .randomAccess then .randomAccess else baseCategory)
  else none

/-- [range.elements.iterator]/4: `get-element(i)`: `std::get<N>(*i)` (or the
`static_cast` to `remove_cv_t<tuple_element_t<N, ...>>` when the base reference
is not a reference). -/
def ElementsIter.getElement (base : Under (Tuple α)) (N : Nat) (i : Nat) : Option α :=
  (base.read i).bind (fun t => t[N]?)

/-- [range.elements.iterator]/5: `iterator(iterator_t<Base> current)` initializes
`current_` with `std::move(current)`. -/
theorem ElementsIter.mk_eq (p : Nat) : (⟨p⟩ : ElementsIter α).current = p := rfl

/-- [range.elements.iterator]/6: the converting constructor from
`iterator<!Const>` initializes `current_` with `std::move(i.current_)`. -/
def ElementsIter.toConst (i : ElementsIter α) : ElementsIter α := i

/-- [range.elements.iterator]/7: `base() const &` returns `current_`. -/
def ElementsIter.base (i : ElementsIter α) : Nat := i.current

/-- [range.elements.iterator]/8: `base() &&` returns `std::move(current_)`. -/
theorem ElementsIter.base_toConst (i : ElementsIter α) : i.toConst.base = i.base := rfl

/-- [range.elements.iterator]/9: `operator*` returns `get-element(current_)`. -/
def ElementsIter.deref (v : ElementsView α) (i : ElementsIter α) : Option α :=
  ElementsIter.getElement v.base v.N i.current

/-- [range.elements.iterator]/10: `operator++` is `++current_; return *this`. -/
def ElementsIter.next (i : ElementsIter α) : ElementsIter α := ⟨i.current + 1⟩

/-- [range.elements.iterator]/11: `operator++(int)` is `++*this` (returning void). -/
def ElementsIter.postInc (i : ElementsIter α) : Unit × ElementsIter α := ((), i.next)

/-- [range.elements.iterator]/12: `operator--` is `--current_; return *this`. -/
def ElementsIter.prev (i : ElementsIter α) : ElementsIter α := ⟨i.current - 1⟩

/-- [range.elements.iterator]/13: `operator+=(n)` is `current_ += n; return *this`.
The offset is a natural number; `n.toNat` is used, so a negative `n` past the
begin of the base has undefined behavior in the draft and is clamped here. -/
def ElementsIter.add (i : ElementsIter α) (n : Int) : ElementsIter α :=
  ⟨i.current + n.toNat⟩

/-- [range.elements.iterator]/14: `operator-=(n)` is `current_ -= n; return *this`. -/
def ElementsIter.sub (i : ElementsIter α) (n : Int) : ElementsIter α := ⟨i.current - n.toNat⟩

/-- [range.elements.iterator]/15: `operator[](n)` is `get-element(current_ + n)`. -/
def ElementsIter.getElem (v : ElementsView α) (i : ElementsIter α) (n : Int) : Option α :=
  (i.add n).deref v

/-- [range.elements.iterator]/16: `operator==(x, y)` is `x.current_ == y.current_`. -/
def ElementsIter.equal (x y : ElementsIter α) : Bool := x.current == y.current

/-- [range.elements.iterator]/17: `operator<(x, y)` is `x.current_ < y.current_`. -/
def ElementsIter.lt (x y : ElementsIter α) : Bool := x.current < y.current

/-- [range.elements.iterator]/18: `operator>(x, y)` is `y < x`. -/
def ElementsIter.gt (x y : ElementsIter α) : Bool := y.lt x

/-- [range.elements.iterator]/19: `operator<=(x, y)` is `!(y < x)`. -/
def ElementsIter.le (x y : ElementsIter α) : Bool := !(y.lt x)

/-- [range.elements.iterator]/20: `operator>=(x, y)` is `!(x < y)`. -/
def ElementsIter.ge (x y : ElementsIter α) : Bool := !(x.lt y)

/-- [range.elements.iterator]/21: `operator<=>(x, y)` is `x.current_ <=> y.current_`. -/
def ElementsIter.cmp (x y : ElementsIter α) : Ordering :=
  if x.current < y.current then .lt else if x.current = y.current then .eq else .gt

/-- [range.elements.iterator]/22: `operator+(x, y)` is `iterator{x} += y`. -/
def ElementsIter.addRight (x : ElementsIter α) (y : Int) : ElementsIter α := x.add y

/-- [range.elements.iterator]/23: `operator+(x, y)` is `y + x`. -/
def ElementsIter.addLeft (x : Int) (y : ElementsIter α) : ElementsIter α := y.add x

/-- [range.elements.iterator]/24: `operator-(x, y)` is `iterator{x} -= y`. -/
def ElementsIter.subDiff (x : ElementsIter α) (y : Int) : ElementsIter α := x.sub y

/-- [range.elements.iterator]/25: `operator-(x, y)` is `x.current_ - y.current_`. -/
def ElementsIter.diff (x y : ElementsIter α) : Int := (x.current : Int) - (y.current : Int)

/-- `operator*` yields the `N`-th component of the tuple at the iterator's
position. -/
theorem ElementsIter.deref_eq (v : ElementsView α) {p : Nat} (h : p < v.base.elems.length) :
    (⟨p⟩ : ElementsIter α).deref v = v.base.elems[p][v.N]? := by
  simp [deref, getElement, Under.read_eq _ h]

/-- `operator++` moves to the next tuple. -/
theorem ElementsIter.next_current (i : ElementsIter α) : i.next.current = i.current + 1 := rfl

/-- `operator--` moves to the previous tuple. -/
theorem ElementsIter.prev_current (i : ElementsIter α) : i.prev.current = i.current - 1 := rfl

/-- `operator+=` with a natural offset advances the underlying iterator. -/
theorem ElementsIter.add_toNat (i : ElementsIter α) (n : Int) :
    (i.add n).current = i.current + n.toNat := rfl

/-- `operator-=` moves the underlying iterator back by `n`. -/
theorem ElementsIter.sub_toNat (i : ElementsIter α) (n : Int) :
    (i.sub n).current = i.current - n.toNat := rfl

/-- `operator[]` reads the tuple at offset `n`. -/
theorem ElementsIter.getElem_eq (v : ElementsView α) (i : ElementsIter α) (n : Int) :
    i.getElem v n = (i.add n).deref v := rfl

/-- `operator==` compares the underlying iterators. -/
theorem ElementsIter.equal_iff (x y : ElementsIter α) : x.equal y = true ↔ x.current = y.current :=
  beq_iff_eq

/-- `operator<` compares the underlying iterators. -/
theorem ElementsIter.lt_iff (x y : ElementsIter α) : x.lt y = true ↔ x.current < y.current := by
  simp [lt]

/-- [range.elements.iterator]/18-20: `>`, `<=`, `>=` are defined from `<`. -/
theorem ElementsIter.gt_eq (x y : ElementsIter α) : x.gt y = y.lt x := rfl
theorem ElementsIter.le_eq (x y : ElementsIter α) : x.le y = !y.lt x := rfl
theorem ElementsIter.ge_eq (x y : ElementsIter α) : x.ge y = !x.lt y := rfl

/-- [range.elements.iterator]/21: `x <=> y` is `lt`, `eq` or `gt` according to
the underlying iterators. -/
theorem ElementsIter.cmp_eq (x y : ElementsIter α) :
    x.cmp y = (if x.current < y.current then Ordering.lt else if x.current = y.current then Ordering.eq else Ordering.gt) := rfl

/-- [range.elements.iterator]/25: the difference of two iterators is the
difference of the underlying iterators. -/
theorem ElementsIter.diff_eq (x y : ElementsIter α) :
    x.diff y = (x.current : Int) - (y.current : Int) := rfl

/-- Iterating from `begin()` with `operator++` presents the elements of the
view: the `k`-th dereference is the `N`-th component of the `k`-th tuple. -/
theorem ElementsView.deref_begin_add (v : ElementsView α) (k : Nat)
    (hk : k < v.base.elems.length) :
    ((⟨v.begin'⟩ : ElementsIter α).add k).deref v = v.base.elems[k][v.N]? := by
  simp only [ElementsIter.add, Int.toNat_natCast, ElementsIter.deref, ElementsIter.getElement,
    ElementsView.begin', Under.begin, Nat.zero_add, Under.read_eq _ hk]
  rfl

/-! ## [range.elements.sentinel] Class template `elements_view::sentinel` -/

/-- [range.elements.sentinel]/1: `elements_view::sentinel<Const>` holds `end_`,
the sentinel of `Base`. -/
structure ElementsSentinel (α : Type) where
  /-- `end_` -/
  end_ : Nat
  deriving Repr

/-- [range.elements.sentinel]/2: `sentinel(sentinel_t<Base> end)` initializes
`end_` with `std::move(end)`. -/
theorem ElementsSentinel.mk_eq (p : Nat) : (⟨p⟩ : ElementsSentinel α).end_ = p := rfl

/-- [range.elements.sentinel]/3: the converting constructor from
`sentinel<!Const>` initializes `end_` with `std::move(other.end_)`. -/
def ElementsSentinel.toConst (s : ElementsSentinel α) : ElementsSentinel α := s

/-- [range.elements.sentinel]/4: `base()` returns `end_`. -/
def ElementsSentinel.base (s : ElementsSentinel α) : Nat := s.end_

/-- [range.elements.sentinel]/5: `operator==(x, y)` is `x.current_ == y.end_`. -/
def ElementsSentinel.eqIter (x : ElementsIter α) (y : ElementsSentinel α) : Bool :=
  x.current == y.end_

/-- [range.elements.sentinel]/6: `operator-(x, y)` is `x.current_ - y.end_`. -/
def ElementsSentinel.diffIter (x : ElementsIter α) (y : ElementsSentinel α) : Int :=
  (x.current : Int) - (y.end_ : Int)

/-- [range.elements.sentinel]/7: `operator-(x, y)` is `x.end_ - y.current_`. -/
def ElementsSentinel.diffSentinel (x : ElementsSentinel α) (y : ElementsIter α) : Int :=
  (x.end_ : Int) - (y.current : Int)

/-- [range.elements.sentinel]/5: an iterator equals the sentinel exactly at the
end of the base range. -/
theorem ElementsSentinel.eqIter_iff (x : ElementsIter α) (y : ElementsSentinel α) :
    ElementsSentinel.eqIter x y = true ↔ x.current = y.end_ := beq_iff_eq

/-- [range.elements.sentinel]/6: `x - sentinel` is the negated distance to the end. -/
theorem ElementsSentinel.diffIter_eq (x : ElementsIter α) (y : ElementsSentinel α) :
    ElementsSentinel.diffIter x y = -((y.end_ : Int) - (x.current : Int)) := by
  simp [ElementsSentinel.diffIter]
  omega

/-- [range.elements.sentinel]/7: `sentinel - x` is the distance to the end. -/
theorem ElementsSentinel.diffSentinel_eq (x : ElementsSentinel α) (y : ElementsIter α) :
    ElementsSentinel.diffSentinel x y = -ElementsSentinel.diffIter y x := by
  simp [ElementsSentinel.diffSentinel, ElementsSentinel.diffIter]
  omega

/-- [range.elements.view]/1: `end()` returns a sentinel at `ranges::end(base_)`
when `V` is not a common range. -/
theorem ElementsView.end'_sentinel (v : ElementsView α) :
    v.end' false = .sentinel v.base.endPos := by simp [end']

/-- [range.elements.view]/1: `end()` returns an iterator at `ranges::end(base_)`
when `V` is a common range. -/
theorem ElementsView.end'_iterator (v : ElementsView α) :
    v.end' true = .iterator v.base.endPos := by simp [end']

end CppStd.Ranges.Part05
