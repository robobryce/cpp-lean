import CppStd.Ranges.Part05.Model

/-!
# [range.enumerate] Enumerate view
-/

namespace CppStd.Ranges.Part05

/-! ## [range.enumerate.overview] Overview -/

/-- [range.enumerate.overview]/1: `enumerate_view` is a view whose elements
represent both the position and the value from a sequence of elements. -/
structure EnumerateView (α : Type) where
  /-- `base_`: a view with movable references. -/
  base : Under α
  deriving Repr

/-- [range.enumerate.overview]/1: the elements of an `enumerate_view`: pairs of
the position and the value. -/
def EnumerateView.elems (v : EnumerateView α) : List (Nat × α) :=
  v.base.elems.zipIdx.map Prod.swap

/-- [range.enumerate.overview]/2: `views::enumerate(E)` is expression-equivalent
to `enumerate_view<views::all_t<decltype((E))>>(E)`. -/
def viewsEnumerate (u : Under α) : EnumerateView α := ⟨u⟩

/-- [range.enumerate.overview]/2: the elements presented by `views::enumerate`
are the position/value pairs of `E`. -/
theorem viewsEnumerate_elems (u : Under α) :
    (viewsEnumerate u).elems = u.elems.zipIdx.map Prod.swap := rfl

/-- [range.enumerate.overview]/2 (example): `views::enumerate({1, 2, 3})`
yields `(0, 1)`, `(1, 2)`, `(2, 3)`, printed as `0:1 1:2 2:3`. -/
theorem enumerate_example :
    (EnumerateView.elems ⟨⟨[1, 2, 3]⟩⟩ : List (Nat × Nat)) = [(0, 1), (1, 2), (2, 3)] := by
  simp [EnumerateView.elems]

/-! ## [range.enumerate.view] Class template `enumerate_view` -/

/-- [range.enumerate.view]/1: `enumerate_view::begin()` returns
`iterator<Const>(ranges::begin(base_), 0)`. -/
def EnumerateView.begin' (v : EnumerateView α) : Nat × Nat := (v.base.begin, 0)

/-- [range.enumerate.view]/1: `end()` returns
`iterator<Const>(ranges::end(base_), ranges::distance(base_))` when `V` is a
forward, common, sized range, and `sentinel<Const>(ranges::end(base_))`
otherwise. -/
inductive EnumerateEnd (α : Type) where
  /-- `iterator<Const>{ranges::end(base_), ranges::distance(base_)}` -/
  | iterator (p : Nat)
  /-- `sentinel<Const>(ranges::end(base_))` -/
  | sentinel (p : Nat)
  deriving Repr

/-- [range.enumerate.view]/1: `end()` by the facts of `V`. -/
def EnumerateView.end' (v : EnumerateView α) (forward common sized : Bool) : EnumerateEnd α :=
  if forward && common && sized then .iterator v.base.endPos else .sentinel v.base.endPos

/-- [range.enumerate.view]/1: `enumerate_view::size()` returns `ranges::size(base_)`. -/
def EnumerateView.size (v : EnumerateView α) : Nat := v.base.size

/-- [range.enumerate.view]/1: `enumerate_view::reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def EnumerateView.reserveHint (v : EnumerateView α) : Nat := v.base.reserveHint

/-- [range.enumerate.view]/2: `enumerate_view(V base)` initializes `base_` with
`std::move(base)`. -/
theorem EnumerateView.mk_eq (u : Under α) : (⟨u⟩ : EnumerateView α).base = u := rfl

/-- [range.enumerate.view]/1: `begin()` is at the base's begin with index `0`. -/
theorem EnumerateView.begin'_eq (v : EnumerateView α) : v.begin' = (0, 0) := rfl

/-- [range.enumerate.view]/1: `size()` is the number of elements of the base. -/
theorem EnumerateView.size_eq (v : EnumerateView α) : v.size = v.elems.length := by
  simp [size, Under.size, elems, List.length_zipIdx, List.length_map]

/-- [range.enumerate.view]/1: for a forward, common, sized base, `end()` is an
iterator at the end with index `ranges::distance(base_)`. -/
theorem EnumerateView.end'_iterator (v : EnumerateView α) (f c s : Bool) (h : f && c && s) :
    v.end' f c s = .iterator v.base.endPos := by
  simp [end', h]

/-- [range.enumerate.view]/1: otherwise `end()` is a sentinel at the base's end. -/
theorem EnumerateView.end'_sentinel (v : EnumerateView α) (f c s : Bool) (h : ¬ (f && c && s)) :
    v.end' f c s = .sentinel v.base.endPos := by
  simp [end', h]

/-! ## [range.enumerate.iterator] Class template `enumerate_view::iterator` -/

/-- [range.enumerate.iterator]/1: the iterator holds `current_` (an iterator of
`Base`) and `pos_` (the index, of `difference_type`). -/
structure EnumerateIter (α : Type) where
  /-- `current_` -/
  current : Nat
  /-- `pos_` -/
  pos : Nat
  deriving Repr

/-- [range.enumerate.iterator]/2: `iterator_concept` is `random_access_iterator_tag`,
`bidirectional_iterator_tag`, `forward_iterator_tag` or `input_iterator_tag`
according as `Base` models the corresponding range concept. -/
def EnumerateIter.iteratorConcept (baseFacts : RangeFacts) : IteratorTag :=
  if baseFacts.randomAccess then .randomAccess
  else if baseFacts.bidirectional then .bidirectional
  else if baseFacts.forward then .forward
  else .input

/-- [range.enumerate.iterator]/3: `reference-type(pos, value)` is
`tuple<difference_type, range_reference_t<Base>>(pos, value)`. -/
def EnumerateReference (α : Type) := Nat × α

/-- [range.enumerate.iterator]/4: the default constructor value-initializes
`current_` and `pos_` (to `0`). -/
def EnumerateIter.default : EnumerateIter α := ⟨0, 0⟩

/-- [range.enumerate.iterator]/5: `iterator(iterator_t<Base> current, difference_type pos)`
initializes `current_` with `std::move(current)` and `pos_` with `pos`. -/
theorem EnumerateIter.mk_current (c p : Nat) : (⟨c, p⟩ : EnumerateIter α).current = c := rfl

theorem EnumerateIter.mk_pos (c p : Nat) : (⟨c, p⟩ : EnumerateIter α).pos = p := rfl

/-- [range.enumerate.iterator]/6: the converting constructor from
`iterator<!Const>` initializes `current_` with `i.current_` and `pos_` with `i.pos_`. -/
def EnumerateIter.toConst (i : EnumerateIter α) : EnumerateIter α := i

/-- [range.enumerate.iterator]/7: `base() const &` returns `current_`. -/
def EnumerateIter.base (i : EnumerateIter α) : Nat := i.current

/-- [range.enumerate.iterator]/8: `base() &&` returns `std::move(current_)`. -/
theorem EnumerateIter.base_toConst (i : EnumerateIter α) : i.toConst.base = i.base := rfl

/-- [range.enumerate.iterator]/9: `index()` returns `pos_`. -/
def EnumerateIter.index (i : EnumerateIter α) : Nat := i.pos

/-- [range.enumerate.iterator]/10: `operator*` returns
`reference-type(pos_, *current_)`. -/
def EnumerateIter.deref (v : EnumerateView α) (i : EnumerateIter α) : Option (Nat × α) :=
  (v.base.read i.current).map (fun a => (i.pos, a))

/-- [range.enumerate.iterator]/11: `operator++` is
`++current_; ++pos_; return *this`. -/
def EnumerateIter.next (i : EnumerateIter α) : EnumerateIter α := ⟨i.current + 1, i.pos + 1⟩

/-- [range.enumerate.iterator]/12: `operator++(int)` is equivalent to `++*this`
(returns void). -/
def EnumerateIter.postInc (i : EnumerateIter α) : Unit × EnumerateIter α := ((), i.next)

/-- [range.enumerate.iterator]/13: `operator--` is
`--current_; --pos_; return *this`. -/
def EnumerateIter.prev (i : EnumerateIter α) : EnumerateIter α := ⟨i.current - 1, i.pos - 1⟩

/-- [range.enumerate.iterator]/14: `operator+=(n)` is
`current_ += n; pos_ += n; return *this`; the offset is natural (a negative
`n` past the begin has undefined behavior in the draft and is clamped here). -/
def EnumerateIter.add (i : EnumerateIter α) (n : Int) : EnumerateIter α :=
  ⟨i.current + n.toNat, i.pos + n.toNat⟩

/-- [range.enumerate.iterator]/15: `operator-=(n)` is
`current_ -= n; pos_ -= n; return *this`. -/
def EnumerateIter.sub (i : EnumerateIter α) (n : Int) : EnumerateIter α :=
  ⟨i.current - n.toNat, i.pos - n.toNat⟩

/-- [range.enumerate.iterator]/16: `operator[](n)` is
`reference-type(pos_ + n, current_[n])`. -/
def EnumerateIter.getElem (v : EnumerateView α) (i : EnumerateIter α) (n : Int) : Option (Nat × α) :=
  (v.base.read (i.current + n.toNat)).map (fun a => (i.pos + n.toNat, a))

/-- [range.enumerate.iterator]/17: `operator==(x, y)` is `x.pos_ == y.pos_`. -/
def EnumerateIter.equal (x y : EnumerateIter α) : Bool := x.pos == y.pos

/-- [range.enumerate.iterator]/18: `operator<=>(x, y)` is `x.pos_ <=> y.pos_`. -/
def EnumerateIter.cmp (x y : EnumerateIter α) : Ordering :=
  if x.pos < y.pos then .lt else if x.pos = y.pos then .eq else .gt

/-- [range.enumerate.iterator]/19: `operator+(x, y)` is `auto temp = x; temp += y; return temp`. -/
def EnumerateIter.addRight (x : EnumerateIter α) (y : Int) : EnumerateIter α := x.add y

/-- [range.enumerate.iterator]/20: `operator+(x, y)` is `y + x`. -/
def EnumerateIter.addLeft (x : Int) (y : EnumerateIter α) : EnumerateIter α := y.add x

/-- [range.enumerate.iterator]/21: `operator-(x, y)` is `auto temp = x; temp -= y; return temp`. -/
def EnumerateIter.subDiff (x : EnumerateIter α) (y : Int) : EnumerateIter α := x.sub y

/-- [range.enumerate.iterator]/22: `operator-(x, y)` is `x.pos_ - y.pos_`. -/
def EnumerateIter.diff (x y : EnumerateIter α) : Int := (x.pos : Int) - (y.pos : Int)

/-- [range.enumerate.iterator]/23: `iter_move(i)` is
`tuple<difference_type, range_rvalue_reference_t<Base>>(i.pos_, ranges::iter_move(i.current_))`;
the rvalue reference is the value in the model. -/
def EnumerateIter.iterMove (v : EnumerateView α) (i : EnumerateIter α) : Option (Nat × α) :=
  i.deref v

/-- `operator*` yields the pair of the index and the element at the iterator's
position. -/
theorem EnumerateIter.deref_eq (v : EnumerateView α) {p : Nat} (h : p < v.base.elems.length) :
    (⟨p, k⟩ : EnumerateIter α).deref v = some (k, v.base.elems[p]) := by
  simp [deref, Under.read_eq _ h]

/-- `index()` is the position. -/
theorem EnumerateIter.index_eq (i : EnumerateIter α) : i.index = i.pos := rfl

/-- `operator++` advances both the underlying iterator and the index. -/
theorem EnumerateIter.next_eq (i : EnumerateIter α) :
    i.next = ⟨i.current + 1, i.pos + 1⟩ := rfl

/-- `operator--` moves both back. -/
theorem EnumerateIter.prev_eq (i : EnumerateIter α) :
    i.prev = ⟨i.current - 1, i.pos - 1⟩ := rfl

/-- `operator+=(n)` advances both by `n`. -/
theorem EnumerateIter.add_eq (i : EnumerateIter α) (n : Int) :
    i.add n = ⟨i.current + n.toNat, i.pos + n.toNat⟩ := rfl

/-- `operator-=(n)` moves both back by `n`. -/
theorem EnumerateIter.sub_eq (i : EnumerateIter α) (n : Int) :
    i.sub n = ⟨i.current - n.toNat, i.pos - n.toNat⟩ := rfl

/-- [range.enumerate.iterator]/17: two iterators compare equal exactly when
their positions agree. -/
theorem EnumerateIter.equal_iff (x y : EnumerateIter α) : x.equal y = true ↔ x.pos = y.pos :=
  beq_iff_eq

/-- [range.enumerate.iterator]/18: `x <=> y` compares the positions. -/
theorem EnumerateIter.cmp_eq (x y : EnumerateIter α) :
    x.cmp y = (if x.pos < y.pos then Ordering.lt else if x.pos = y.pos then Ordering.eq else Ordering.gt) := rfl

/-- [range.enumerate.iterator]/22: the difference is the difference of positions. -/
theorem EnumerateIter.diff_eq (x y : EnumerateIter α) : x.diff y = (x.pos : Int) - (y.pos : Int) := rfl

/-- Iterating from `begin()`, the `k`-th position has index `k`. -/
theorem EnumerateView.begin_add_index (v : EnumerateView α) (k : Nat) :
    ((⟨v.begin'.1, v.begin'.2⟩ : EnumerateIter α).add k).pos = k := by
  simp [EnumerateIter.add, Int.toNat_natCast, begin']

/-- [range.enumerate.iterator]/10: the `k`-th element of the view is `(k, base[k])`. -/
theorem EnumerateView.deref_begin_add (v : EnumerateView α) {k : Nat} (hk : k < v.base.elems.length) :
    ((⟨v.begin'.1, v.begin'.2⟩ : EnumerateIter α).add k).deref v = some (k, v.base.elems[k]) := by
  simp only [EnumerateIter.add, Int.toNat_natCast, begin', Under.begin, Nat.zero_add,
    EnumerateIter.deref, Under.read_eq _ hk]
  rfl

/-! ## [range.enumerate.sentinel] Class template `enumerate_view::sentinel` -/

/-- [range.enumerate.sentinel]/1: the sentinel holds `end_`, the sentinel of
`Base`. -/
structure EnumerateSentinel (α : Type) where
  /-- `end_` -/
  end_ : Nat
  deriving Repr

/-- [range.enumerate.sentinel]/2: `sentinel(sentinel_t<Base> end)` initializes
`end_` with `std::move(end)`. -/
theorem EnumerateSentinel.mk_eq (p : Nat) : (⟨p⟩ : EnumerateSentinel α).end_ = p := rfl

/-- [range.enumerate.sentinel]/3: the converting constructor from
`sentinel<!Const>` initializes `end_` with `std::move(other.end_)`. -/
def EnumerateSentinel.toConst (s : EnumerateSentinel α) : EnumerateSentinel α := s

/-- [range.enumerate.sentinel]/4: `base()` returns `end_`. -/
def EnumerateSentinel.base (s : EnumerateSentinel α) : Nat := s.end_

/-- [range.enumerate.sentinel]/5: `operator==(x, y)` is `x.current_ == y.end_`. -/
def EnumerateSentinel.eqIter (x : EnumerateIter α) (y : EnumerateSentinel α) : Bool :=
  x.current == y.end_

/-- [range.enumerate.sentinel]/6: `operator-(x, y)` is `x.current_ - y.end_`. -/
def EnumerateSentinel.diffIter (x : EnumerateIter α) (y : EnumerateSentinel α) : Int :=
  (x.current : Int) - (y.end_ : Int)

/-- [range.enumerate.sentinel]/7: `operator-(x, y)` is `x.end_ - y.current_`. -/
def EnumerateSentinel.diffSentinel (x : EnumerateSentinel α) (y : EnumerateIter α) : Int :=
  (x.end_ : Int) - (y.current : Int)

/-- [range.enumerate.sentinel]/5: an iterator equals the sentinel exactly at the
end of the base range. -/
theorem EnumerateSentinel.eqIter_iff (x : EnumerateIter α) (y : EnumerateSentinel α) :
    EnumerateSentinel.eqIter x y = true ↔ x.current = y.end_ := beq_iff_eq

/-- [range.enumerate.sentinel]/6: `x - sentinel` is the negated distance to the end. -/
theorem EnumerateSentinel.diffIter_eq (x : EnumerateIter α) (y : EnumerateSentinel α) :
    EnumerateSentinel.diffIter x y = -((y.end_ : Int) - (x.current : Int)) := by
  simp [EnumerateSentinel.diffIter]
  omega

/-- [range.enumerate.sentinel]/7: `sentinel - x` is the distance to the end. -/
theorem EnumerateSentinel.diffSentinel_eq (x : EnumerateSentinel α) (y : EnumerateIter α) :
    EnumerateSentinel.diffSentinel x y = -EnumerateSentinel.diffIter y x := by
  simp [EnumerateSentinel.diffSentinel, EnumerateSentinel.diffIter]
  omega

end CppStd.Ranges.Part05
