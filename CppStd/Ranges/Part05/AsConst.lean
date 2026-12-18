import CppStd.Ranges.Part05.Model

/-!
# [range.as.const] As const view
-/

namespace CppStd.Ranges.Part05

/-! ## [range.as.const.overview] Overview -/

/-- [range.as.const.overview]/1: `as_const_view` presents a view of an
underlying sequence as constant; the elements cannot be modified. -/
structure AsConstView (α : Type) where
  /-- `base_`: an input range. -/
  base : Under α
  /-- `V` models `input_range`. -/
  input : Bool
  deriving Repr

/-- [range.as.const.overview]/1: the elements of an `as_const_view` are those of
its base. -/
def AsConstView.elems (v : AsConstView α) : List α := v.base.elems

/-- [range.as.const.overview]/2: the result of `views::as_const(E)`. -/
inductive AsConstAdaptor (α : Type) where
  /-- `views::all(E)` when `views::all_t<T>` models `constant_range`. -/
  | all (u : Under α)
  /-- `auto(views::empty<const X>)` when `U` denotes `empty_view<X>`. -/
  | emptyView
  /-- `optional<const X&>(E)` when `U` denotes `optional<X&>`. -/
  | optionalConst
  /-- `span<const X, Extent>(E)` when `U` denotes `span<X, Extent>`. -/
  | spanConst
  /-- `ref_view(static_cast<const X&>(E.base()))` when `U` denotes `ref_view<X>`
      and `const X` models `constant_range`. -/
  | refViewConst
  /-- `ref_view(static_cast<const U&>(E))` when `E` is an lvalue, `const U`
      models `constant_range` and `U` does not model `view`. -/
  | refViewLvalue
  /-- `as_const_view(E)` otherwise. -/
  | view (v : AsConstView α)
  deriving Repr

/-- The kind of the `views::as_const` result, in the order of
[range.as.const.overview]/2. -/
abbrev AsConstKind := Nat

/-- [range.as.const.overview]/2: `views::as_const(E)` selected by kind. -/
def viewsAsConst (u : Under α) (kind : AsConstKind) : AsConstAdaptor α :=
  match kind with
  | 0 => .all u
  | 1 => .emptyView
  | 2 => .optionalConst
  | 3 => .spanConst
  | 4 => .refViewConst
  | 5 => .refViewLvalue
  | _ => .view ⟨u, true⟩

/-- [range.as.const.overview]/2: the first branch (`views::all(E)`, when the
range is already constant) presents the elements of `E`. -/
theorem viewsAsConst_all_elems (u : Under α) : viewsAsConst u 0 = .all u := rfl

/-- [range.as.const.overview]/2: the last branch wraps `E` in an
`as_const_view`. -/
theorem viewsAsConst_view (u : Under α) : viewsAsConst u 6 = .view ⟨u, true⟩ := rfl

/-- [range.as.const.overview]/3 (example): `views::as_const(beat)` yields a
range whose elements cannot be modified; the element values are unchanged. -/
theorem asConst_example :
    (AsConstView.elems ⟨⟨['m', 'c']⟩, true⟩ : List Char) = ['m', 'c'] := rfl

/-! ## [range.as.const.view] Class template `as_const_view` -/

/-- [range.as.const.view]/1: `as_const_view::begin()` returns
`ranges::cbegin(base_)`: an iterator at offset `0` that yields `const`
elements. -/
def AsConstView.begin' (v : AsConstView α) : Nat := v.base.begin

/-- [range.as.const.view]/1: `as_const_view::end()` returns `ranges::cend(base_)`. -/
def AsConstView.end' (v : AsConstView α) : Nat := v.base.endPos

/-- [range.as.const.view]/1: `as_const_view::size()` returns `ranges::size(base_)`. -/
def AsConstView.size (v : AsConstView α) : Nat := v.base.size

/-- [range.as.const.view]/1: `as_const_view::reserve_hint()` returns
`ranges::reserve_hint(base_)`. -/
def AsConstView.reserveHint (v : AsConstView α) : Nat := v.base.reserveHint

/-- Reading through a `const` iterator of an `as_const_view`: the element at
the iterator's offset; the view provides no operation that modifies the base
(`constant_range`). -/
def AsConstView.read (v : AsConstView α) (p : Nat) : Option α := v.base.read p

/-- [range.as.const.view]/2: `as_const_view(V base)` initializes `base_` with
`std::move(base)`. -/
theorem AsConstView.mk_eq (u : Under α) (i : Bool) : (⟨u, i⟩ : AsConstView α).base = u := rfl

/-- [range.as.const.view]/1: `begin()` is at offset `0`. -/
theorem AsConstView.begin'_eq (v : AsConstView α) : v.begin' = 0 := rfl

/-- [range.as.const.view]/1: `end()` is at `ranges::size(base_)`. -/
theorem AsConstView.end'_eq (v : AsConstView α) : v.end' = v.base.elems.length := rfl

/-- [range.as.const.view]/1: `size()` is the number of elements of the base. -/
theorem AsConstView.size_eq (v : AsConstView α) : v.size = v.elems.length := rfl

/-- [range.as.const.view]/1: `reserve_hint()` equals `ranges::reserve_hint` of the base. -/
theorem AsConstView.reserveHint_eq (v : AsConstView α) : v.reserveHint = v.base.reserveHint := rfl

/-- Dereferencing the iterator at offset `p` yields the `p`-th element of the
base (which is presented as `const`). -/
theorem AsConstView.read_eq (v : AsConstView α) {p : Nat} (h : p < v.base.elems.length) :
    v.read p = some v.base.elems[p] := Under.read_eq _ h

/-- [range.as.const.overview]/2: when `views::all_t<T>` models `constant_range`
the first branch `views::all(E)` is taken (kind `0`). -/
def AsConstView.allKind (constant : Bool) : AsConstKind := if constant then 0 else 6

theorem viewsAsConst_of_constant (u : Under α) (constant : Bool) (h : constant = true) :
    viewsAsConst u (AsConstView.allKind constant) = .all u := by
  simp [AsConstView.allKind, viewsAsConst, h]

/-- [range.as.const.overview]/2: when `const U` does not model `constant_range`
(and none of the earlier branches apply) the last branch wraps `E`. -/
theorem viewsAsConst_of_not_constant (u : Under α) (constant : Bool) (h : constant = false) :
    viewsAsConst u (AsConstView.allKind constant) = .view ⟨u, true⟩ := by
  simp [AsConstView.allKind, viewsAsConst, h]

end CppStd.Ranges.Part05
