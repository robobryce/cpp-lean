import CppStd.Ranges.Part05.Model

/-!
# [range.common] Common view
-/

namespace CppStd.Ranges.Part05

/-! ## [range.common.overview] Overview -/

/-- [range.common.overview]/1: `common_view` turns a view with different
iterator and sentinel types into a view of the same elements whose iterator
and sentinel have the same type: the model records the base range and the
facts of the base (non-common, with copyable iterators). -/
structure CommonView (α : Type) where
  /-- `base_` -/
  base : Under α
  /-- Facts about `V`: not a common range, iterators copyable. -/
  facts : RangeFacts
  /-- `!common_range<V>` -/
  notCommon : facts.common = false
  deriving Repr

/-- [range.common.overview]/1: the elements of a `common_view` are those of its
base. -/
def CommonView.elems (v : CommonView α) : List α := v.base.elems

/-- [range.common.overview]/2: `common_view` is useful for calling legacy
algorithms that expect a range's iterator and sentinel types to be the same;
the legacy algorithm `count(first, last)` is modeled by a function on two
positions. -/
def legacyCount (first last : Nat) (read : Nat → Option α) : Nat :=
  (List.range (last - first)).filterMap read |>.length

/-- [range.common.overview]/3: the result of `views::common(E)`: either
`views::all(E)` (when `E` models `common_range`) or `common_view{E}`. -/
inductive CommonAdaptor (α : Type) where
  /-- `views::all(E)` -/
  | all (u : Under α)
  /-- `common_view{E}` -/
  | view (v : CommonView α)
  deriving Repr

/-- [range.common.overview]/3: `views::common(E)` is expression-equivalent to
`views::all(E)` if `decltype((E))` models `common_range`, and to
`common_view{E}` otherwise. -/
def viewsCommon (u : Under α) (common : Bool) : CommonAdaptor α :=
  if common then .all u else .view ⟨u, .none, rfl⟩

/-- [range.common.overview]/3: either way the presented elements are those of
`E`. -/
theorem viewsCommon_elems (u : Under α) (common : Bool) :
    (match viewsCommon u common with
      | .all u' => u'.elems
      | .view v => v.elems) = u.elems := by
  have h : viewsCommon u common = if common then .all u else .view ⟨u, .none, rfl⟩ := rfl
  rw [h]
  by_cases hc : common = true
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    rfl

/-! ## [range.common.view] Class template `common_view` -/

/-- [range.common.view]/1: `common_iterator<iterator_t<V>, sentinel_t<V>>`:
either an iterator at an offset or the sentinel. -/
inductive CommonIterator (α : Type) where
  /-- an iterator at offset `p` -/
  | iterator (p : Nat)
  /-- the sentinel -/
  | sentinel
  deriving Repr

/-- `operator*` of a `common_iterator`: the element at the iterator's offset
(`none` at the sentinel). -/
def CommonIterator.deref (x : CommonIterator α) (base : Under α) : Option α :=
  match x with
  | .iterator p => base.read p
  | .sentinel => none

/-- `operator==(x, y)` on `common_iterator`s: an iterator equals the sentinel
exactly at the end of the base range; two iterators compare by offset. -/
def CommonIterator.equal (x : CommonIterator α) (base : Under α) (y : CommonIterator α) : Bool :=
  match x, y with
  | .iterator p, .iterator q => p == q
  | .iterator p, .sentinel => p == base.size
  | .sentinel, .iterator q => base.size == q
  | .sentinel, .sentinel => true

/-- [range.common.view]/1: `common_view::begin()`:
`ranges::begin(base_)` when `V` is random access and sized (the base iterator
is returned directly), otherwise a `common_iterator` holding `ranges::begin(base_)`. -/
def CommonView.begin' (_v : CommonView α) : CommonIterator α :=
  .iterator 0

/-- [range.common.view]/1: `common_view::end()`:
`ranges::begin(base_) + ranges::distance(base_)` when `V` is random access
and sized, otherwise a `common_iterator` holding `ranges::end(base_)`. -/
def CommonView.end' (v : CommonView α) : CommonIterator α :=
  if v.facts.randomAccess && v.facts.sized then .iterator (v.base.begin + v.base.size)
  else .sentinel

/-- [range.common.view]/1: `begin()` is an iterator at `ranges::begin(base_)`. -/
theorem CommonView.begin'_eq (v : CommonView α) : v.begin' = .iterator v.base.begin := rfl

/-- [range.common.view]/1: `common_view::size()` returns `ranges::size(base_)`. -/
def CommonView.size (v : CommonView α) : Nat := v.base.size

/-- [range.common.view]/1: `common_view::reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def CommonView.reserveHint (v : CommonView α) : Nat := v.base.reserveHint

/-- [range.common.view]/2: `common_view(V base)` initializes `base_` with
`std::move(base)`. -/
theorem CommonView.mk_eq (u : Under α) (f : RangeFacts) (h : f.common = false) :
    (⟨u, f, h⟩ : CommonView α).base = u := rfl

/-- [range.common.view]/1: `begin()` of a random access sized base returns the
base's begin iterator directly. -/
theorem CommonView.begin'_randomAccessSized (v : CommonView α) : v.begin' = .iterator 0 := rfl

/-- [range.common.view]/1: `end()` of a random access sized base is
`begin + distance`, i.e. an iterator at the end position. -/
theorem CommonView.end'_randomAccessSized (v : CommonView α) (hra : v.facts.randomAccess = true)
    (hs : v.facts.sized = true) : v.end' = .iterator v.base.endPos := by
  simp [end', hra, hs, Under.endPos, Under.size, Under.begin]

/-- [range.common.view]/1: for a non-random-access (or non-sized) base, `end()`
is a `common_iterator` holding the sentinel. -/
theorem CommonView.end'_sentinel (v : CommonView α) (h : ¬ (v.facts.randomAccess && v.facts.sized)) :
    v.end' = .sentinel := by
  simp [end', h]

/-- [range.common.view]/1: dereferencing `begin()` yields the first element of
the base range when it is nonempty. -/
theorem CommonIterator.deref_begin (v : CommonView α) (hne : 0 < v.base.size) :
    v.begin'.deref v.base = some v.base.elems[0] := by
  have h0 : 0 < v.base.elems.length := hne
  rw [CommonView.begin'_eq, CommonIterator.deref, Under.begin, Under.read_eq _ h0]
  rfl

/-- [range.common.view]/1: iterator and sentinel of a `common_view` compare
equal exactly when the iterator is at the end of the base range. -/
theorem CommonIterator.eq_sentinel_iff (v : CommonView α) (p : Nat) :
    (CommonIterator.iterator p).equal v.base .sentinel = true ↔ p = v.base.size := by
  simp [CommonIterator.equal, Under.size, beq_iff_eq]

/-- [range.common.view]/1: `size()` equals the number of elements of the base. -/
theorem CommonView.size_eq (v : CommonView α) : v.size = v.base.elems.length := rfl

/-- [range.common.view]/1: `reserve_hint()` equals `ranges::reserve_hint` of the base. -/
theorem CommonView.reserveHint_eq (v : CommonView α) : v.reserveHint = v.base.reserveHint := rfl

/-- [range.common.view]/1: the const overloads call `ranges::begin/end` on the
const base, modeled by the same positions. -/
theorem CommonView.end'_eq_sentinel (v : CommonView α) : v.end' = .sentinel ∨
    ∃ p, v.end' = .iterator p := by
  unfold end'
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

end CppStd.Ranges.Part05
