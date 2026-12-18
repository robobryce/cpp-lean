import CppStd.Ranges.Part05.Model

/-!
# [range.reverse] Reverse view
-/

namespace CppStd.Ranges.Part05

/-! ## [range.reverse.overview] Overview -/

/-- [range.reverse.overview]/1: `reverse_view` adapts a bidirectional view `V`
(`base_`) and iterates the same elements in reverse order. -/
structure ReverseView (α : Type) where
  /-- `base_` -/
  base : Under α
  /-- `V` models `bidirectional_range`. -/
  bidirectional : Bool
  deriving Repr

/-- [range.reverse.overview]/1: the elements of a `reverse_view` in iteration
order: those of the base, reversed. -/
def ReverseView.elems (r : ReverseView α) : List α := r.base.elems.reverse

/-- [range.reverse.overview]/2: the result of `views::reverse(E)`. -/
inductive ReverseAdaptor (α : Type) where
  /-- `E.base()` when `E` is a (possibly cv-qualified) `reverse_view`. -/
  | base (u : Under α)
  /-- `decay-copy(E)` when `E` is an `optional` that models `view`. -/
  | optional (u : Under α)
  /-- `subrange<I, I, K>(E.end().base(), E.begin().base(), E.size())` /
      `subrange<I, I, K>(E.end().base(), E.begin().base())` when `E` is a
      `cv subrange<reverse_iterator<I>, reverse_iterator<I>, K>`. -/
  | subrange (u : Under α) (sized : Bool)
  /-- `reverse_view{E}` otherwise. -/
  | view (r : ReverseView α)
  deriving Repr

/-- [range.reverse.overview]/2: the presented elements of a `views::reverse`
result. -/
def ReverseAdaptor.elems (x : ReverseAdaptor α) : List α :=
  match x with
  | .base u => u.elems
  | .optional u => u.elems
  | .subrange u _ => u.elems
  | .view r => r.elems

/-- [range.reverse.overview]/2: `views::reverse(E)` is expression-equivalent
to `E.base()` if `E` is a `reverse_view`, to `decay-copy(E)` for an `optional`
view, to the unwrapped `subrange` for a `subrange` of `reverse_iterator`s, and
to `reverse_view{E}` otherwise. -/
def viewsReverseKind (isReverseView isOptional isReverseSubrange : Bool) : Nat :=
  if isReverseView then 0 else if isOptional then 1 else if isReverseSubrange then 2 else 3

/-- [range.reverse.overview]/2: building the result from the kind and (for the
subrange case) the `subrange_kind`. -/
def viewsReverse (u : Under α) (kind : Nat) (sized : Bool) (b : Bool) : ReverseAdaptor α :=
  match kind with
  | 0 => .base u
  | 1 => .optional u
  | 2 => .subrange u sized
  | _ => .view ⟨u, b⟩

/-- [range.reverse.overview]/2: for the first three kinds the presented elements
are those of `E` unwrapped (already in reverse order); for `reverse_view{E}`
they are the elements of `E` reversed. -/
theorem viewsReverse_base_elems (u : Under α) (sized b : Bool) :
    (viewsReverse u 0 sized b).elems = u.elems := rfl

theorem viewsReverse_optional_elems (u : Under α) (sized b : Bool) :
    (viewsReverse u 1 sized b).elems = u.elems := rfl

theorem viewsReverse_subrange_elems (u : Under α) (sized b : Bool) :
    (viewsReverse u 2 sized b).elems = u.elems := rfl

theorem viewsReverse_view_elems (u : Under α) (sized b : Bool) :
    (viewsReverse u 3 sized b).elems = u.elems.reverse := by
  simp [viewsReverse, ReverseAdaptor.elems, ReverseView.elems]

/-- [range.reverse.overview]/3 (example): `0 1 2 3 4` reversed prints
`4 3 2 1 0`. -/
theorem reverse_example :
    (ReverseView.elems ⟨⟨[0, 1, 2, 3, 4]⟩, true⟩ : List Nat) = [4, 3, 2, 1, 0] := by decide

/-! ## [range.reverse.view] Class template `reverse_view` -/

/-- [range.reverse.view]/1: `reverse_iterator<iterator_t<V>>`: an iterator
position `p` of the base seen through `make_reverse_iterator`; position `p`
denotes the element at offset `p - 1` of the base (so that `begin()` is at
`end()` and `end()` is at `begin()`). -/
structure ReverseIter (α : Type) where
  /-- `current` -/
  pos : Nat
  deriving Repr

/-- [range.reverse.view]/1: `reverse_view::begin()` is
`make_reverse_iterator(ranges::next(ranges::begin(base_), ranges::end(base_)))`,
i.e. `make_reverse_iterator(ranges::end(base_))` for a common range; the
result is cached within the `reverse_view` (Remarks). -/
def ReverseView.begin' (r : ReverseView α) : ReverseIter α := ⟨r.base.endPos⟩

/-- [range.reverse.view]/1: `reverse_view::end()` is
`make_reverse_iterator(ranges::begin(base_))`. -/
def ReverseView.end' (r : ReverseView α) : ReverseIter α := ⟨r.base.begin⟩

/-- `operator*` of a `reverse_iterator` at position `p`: `*--p`, i.e. the
element at offset `p - 1` (`none` at `end()`). -/
def ReverseIter.deref (r : ReverseView α) (it : ReverseIter α) : Option α :=
  if 0 < it.pos then r.base.read (it.pos - 1) else none

/-- `operator++` of a `reverse_iterator` moves the base iterator backwards. -/
def ReverseIter.next (it : ReverseIter α) : ReverseIter α := ⟨it.pos - 1⟩

/-- `operator--` of a `reverse_iterator` moves the base iterator forwards. -/
def ReverseIter.prev (it : ReverseIter α) : ReverseIter α := ⟨it.pos + 1⟩

/-- [range.reverse.view]/1: `reverse_view::size()` returns `ranges::size(base_)`. -/
def ReverseView.size (r : ReverseView α) : Nat := r.base.size

/-- [range.reverse.view]/1: `reverse_view::reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def ReverseView.reserveHint (r : ReverseView α) : Nat := r.base.reserveHint

/-- [range.reverse.view]/2: `reverse_view(V base)` initializes `base_` with
`std::move(base)`. -/
theorem ReverseView.mk_eq (u : Under α) (b : Bool) : (⟨u, b⟩ : ReverseView α).base = u := rfl

/-- [range.reverse.view]/1: `begin()` and `end()` are at the base's end and
begin positions respectively. -/
theorem ReverseView.begin'_eq (r : ReverseView α) : r.begin'.pos = r.base.size := rfl

theorem ReverseView.end'_eq (r : ReverseView α) : r.end'.pos = 0 := rfl

/-- [range.reverse.view]/1: `size()` is the number of elements of the base, and
so also the number of elements of the reverse view. -/
theorem ReverseView.size_eq (r : ReverseView α) : r.size = r.elems.length := by
  simp [size, Under.size, elems]

/-- [range.reverse.view]/1: dereferencing `begin()` yields the last element of
the base when it is nonempty. -/
theorem ReverseView.deref_begin (r : ReverseView α) (h : 0 < r.base.elems.length) :
    r.begin'.deref r = some r.base.elems[r.base.elems.length - 1] := by
  show (if 0 < r.base.elems.length then r.base.read (r.base.elems.length - 1) else none) = _
  rw [ite_eq_left h, Under.read_eq _ (by show r.base.elems.length - 1 < r.base.elems.length; omega)]
  rfl

/-- The reverse iterator at position `p` yields the element at offset `p - 1`
of the base. -/
theorem ReverseIter.deref_eq (r : ReverseView α) {p : Nat} (hp : 0 < p) (hlt : p ≤ r.base.elems.length) :
    (⟨p⟩ : ReverseIter α).deref r = some r.base.elems[p - 1] := by
  show (if 0 < p then r.base.read (p - 1) else none) = _
  rw [ite_eq_left hp, Under.read_eq _ (by show p - 1 < r.base.elems.length; omega)]
  rfl

/-- The `k`-th element of the reverse view is the `k`-th element counted from
the end of the base. -/
theorem ReverseView.elems_getElem (r : ReverseView α) (k : Nat) (hk : k < r.base.elems.length) :
    r.base.elems.reverse[k]'(by rw [List.length_reverse]; exact hk) =
      r.base.elems[r.base.elems.length - 1 - k]'(by omega) :=
  List.getElem_reverse (by rw [List.length_reverse]; exact hk)

/-- Iterating the reverse view from `begin()` yields the elements of the base
in reverse order: the first element is the last element of the base. -/
theorem ReverseView.elems_head (r : ReverseView α) (h : 0 < r.base.elems.length) :
    r.elems.head? = some (r.base.elems[r.base.elems.length - 1]'(by omega)) := by
  show r.base.elems.reverse.head? = _
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_reverse]; exact h)]
  exact congrArg some (elems_getElem r 0 h)

end CppStd.Ranges.Part05
