import CppStd.Ranges.Part05.Model

/-!
# [range.concat] Concat view: overview, exposition-only concepts and class
`concat_view`; the iterator is in `CppStd.Ranges.Part05.ConcatIterator`.
-/

namespace CppStd.Ranges.Part05

/-! ## [range.concat.overview] Overview -/

/-- [range.concat.overview]/1: a `concat_view` presents a view that
concatenates all the underlying ranges. The state of a `concat_view<Views...>`
object is its exposition-only member `views_`, a tuple of views; the elements
it presents are the elements of the views, in order. -/
abbrev ConcatView (α : Type) := Pack α

theorem ConcatView.elems_concat (α : Type) (u₁ u₂ : Under α) :
    (⟨[u₁, u₂], by simp⟩ : ConcatView α).elems = u₁.elems ++ u₂.elems := by
  simp [Pack.elems]

/-- The result of `views::concat(Es...)` ([range.concat.overview]/2). -/
inductive ViewsConcat (α : Type) where
  /-- Ill-formed: `views::concat()` is not expression-equivalent to anything
  (`concat_view` requires `sizeof...(Views) > 0`). -/
  | illFormed
  /-- `views::all(E)`: `Es` is a pack with one element. -/
  | all (E : Under α)
  /-- `concat_view(Es...)`: otherwise. -/
  | concat (P : Pack α)
  deriving Repr

/-- [range.concat.overview]/2: the customization point object `views::concat`. -/
def viewsConcat : List (Under α) → ViewsConcat α
  | [] => .illFormed
  | [E] => .all E
  | E :: F :: Es => .concat ⟨E :: F :: Es, by simp⟩

/-- The elements presented by a well-formed result of `views::concat`. -/
def ViewsConcat.elems? : ViewsConcat α → Option (List α)
  | .illFormed => none
  | .all E => some E.elems
  | .concat P => some P.elems

/-- `views::concat(Es...)` presents exactly the elements of the underlying
ranges, whichever form the result takes. -/
theorem viewsConcat_elems (l : List (Under α)) (h : l ≠ []) :
    (viewsConcat l).elems? = some (l.flatMap Under.elems) := by
  cases l with
  | nil => exact absurd rfl h
  | cons E tail =>
      cases tail with
      | nil => simp [viewsConcat, ViewsConcat.elems?]
      | cons F Es => simp [viewsConcat, ViewsConcat.elems?, Pack.elems, List.flatMap_cons]

/-- [range.concat.overview]/2 example: `views::concat(v1, v2, v3, a, s)` prints
`1 2 3 4 5 6 7 8 9`. -/
example : (viewsConcat (α := Nat)
    [{ elems := [1, 2, 3] }, { elems := [4, 5] }, { elems := [] },
      { elems := [6, 7, 8] }, { elems := [9] }]).elems? = some [1, 2, 3, 4, 5, 6, 7, 8, 9] := by
  decide

/-! ## [range.concat.view] Class template `concat_view` -/

/-! ### Exposition-only concepts -/

/-- Reference-qualified types as `common_reference_with` ([concepts.cornercase])
sees them: `T`, `T&`, `T&&` and `const T&`. -/
inductive RefQualifiedType where
  | plain (T : Type)
  | lref (T : Type)
  | rref (T : Type)
  | clref (T : Type)
  deriving Repr

/-- The associated types of a range type `R` that the exposition-only concepts
of [range.concat.view] mention. -/
structure RangeRefs : Type 1 where
  /-- `range_reference_t<R>` -/
  ref : Type
  /-- `range_value_t<R>` -/
  val : Type
  /-- `range_rvalue_reference_t<R>` -/
  rref : Type
  /-- `iterator_t<R>` -/
  iter : Type
  deriving Repr

/-- `concat-indirectly-readable-impl<Ref, RRef, It>`: `*it` is convertible to
`Ref` and `ranges::iter_move(it)` to `RRef` for a const iterator. -/
structure ConcatIndirectlyReadableImpl (Ref RRef : Type) (It : Type) where
  /-- `{ *it } -> convertible_to<Ref>` -/
  deref : It → Ref
  /-- `{ ranges::iter_move(it) } -> convertible_to<RRef>` -/
  iterMove : It → RRef

/-- `concat-indirectly-readable<Rs...>` ([range.concat.view]/1), with the
`common_reference_with` relation of [concepts.cornercase] supplied as `crw`
and the common types `concat-reference-t<Rs...>`, `concat-value-t<Rs...>` and
`concat-rvalue-reference-t<Rs...>` as `CRef`, `CVal`, `CRRef`. -/
structure ConcatIndirectlyReadable (crw : RefQualifiedType → RefQualifiedType → Prop)
    (CRef CVal CRRef : Type) (rs : List RangeRefs) : Type 1 where
  /-- `common_reference_with<concat-reference-t<Rs...>&&, concat-value_t<Rs...>&>` -/
  h1 : crw (.rref CRef) (.lref CVal)
  /-- `common_reference_with<concat-reference-t<Rs...>&&, concat-rvalue-reference-t<Rs...>&&>` -/
  h2 : crw (.rref CRef) (.rref CRRef)
  /-- `common_reference_with<concat-rvalue-reference-t<Rs...>&&, concat-value_t<Rs...> const&>` -/
  h3 : crw (.rref CRRef) (.clref CVal)
  /-- `concat-indirectly-readable-impl<concat-reference-t<Rs...>, concat-rvalue-reference-t<Rs...>, iterator_t<Rs>> && ...` -/
  h4 : ∀ r ∈ rs, Nonempty (ConcatIndirectlyReadableImpl CRef CRRef r.iter)

/-- `concatable<Rs...>` ([range.concat.view]/2): the three common types are
well-formed (given here as the fields `ref`, `val` and `rref`) and
`concat-indirectly-readable<Rs...>` holds. -/
structure Concatable (crw : RefQualifiedType → RefQualifiedType → Prop)
    (rs : List RangeRefs) : Type 1 where
  /-- `concat-reference-t<Rs...>` is well-formed. -/
  ref : Type
  /-- `concat-value-t<Rs...>` is well-formed. -/
  val : Type
  /-- `concat-rvalue-reference-t<Rs...>` is well-formed. -/
  rref : Type
  /-- `concat-indirectly-readable<Rs...>` -/
  readable : ConcatIndirectlyReadable crw ref val rref rs

/-- `concatable` implies `concat-indirectly-readable`. -/
def Concatable.readable' {crw rs} (h : Concatable crw rs) :
    ConcatIndirectlyReadable crw h.ref h.val h.rref rs := h.readable

/-- `concat-is-random-access<Const, Rs...>` ([range.concat.view]/3): all
`maybe-const<Const, R>` model `random_access_range`, and all but the last
(the pack `Fs`) model `common_range`. -/
def concatIsRandomAccess (c : Bool) (rs : List ViewType) : Bool :=
  allRandomAccess c rs && rs.dropLast.all fun V => V.commonAt c

/-- `concat-is-bidirectional<Const, Rs...>` ([range.concat.view]/4). -/
def concatIsBidirectional (c : Bool) (rs : List ViewType) : Bool :=
  allBidirectional c rs && rs.dropLast.all fun V => V.commonAt c

/-- [range.concat.view]/3, /4: `concat-is-random-access` implies
`concat-is-bidirectional`, since `random_access_range` refines
`bidirectional_range`. -/
theorem concatIsBidirectional_of_randomAccess {c : Bool} {rs : List ViewType}
    (h : concatIsRandomAccess c rs = true) : concatIsBidirectional c rs = true := by
  simp only [concatIsRandomAccess, concatIsBidirectional, Bool.and_eq_true] at h ⊢
  exact ⟨allBidirectional_of_randomAccess h.1, h.2⟩

/-- `concat-is-bidirectional` implies `all-forward`, hence the iterator of a
bidirectional concatenation has at least `forward_iterator_tag` as
`iterator_concept`. -/
theorem allForward_of_concatIsBidirectional {c : Bool} {rs : List ViewType}
    (h : concatIsBidirectional c rs = true) : allForward c rs = true :=
  allForward_of_bidirectional (Bool.and_eq_true_iff.1 h).1

/-- `concat-is-random-access` implies `all-random-access`. -/
theorem allRandomAccess_of_concatIsRandomAccess {c : Bool} {rs : List ViewType}
    (h : concatIsRandomAccess c rs = true) : allRandomAccess c rs = true :=
  (Bool.and_eq_true_iff.1 h).1

/-- `concatable` is inherited by sub-packs. -/
def Concatable.sublist {crw rs} (h : Concatable crw rs) {ss : List RangeRefs}
    (hsub : ss ⊆ rs) : Concatable crw ss where
  ref := h.ref
  val := h.val
  rref := h.rref
  readable :=
    { h.readable with
      h4 := fun r hr => h.readable.h4 r (hsub hr) }

/-! ### The class -/

/-- [range.concat.view]/5 (synopsis): the constraints on `concat_view<Views...>`:
every `V` in `Views` is an `input_range` and a `view`, the pack is nonempty and
`concatable<Views...>` holds. -/
structure ConcatViewConstraints (crw) (rs : List RangeRefs) (vs : List ViewType) : Type 1 where
  /-- `view<V> && input_range<V>` for every `V`. -/
  views : ∀ V ∈ vs, V.isView = true ∧ V.self.input = true
  /-- `sizeof...(Views) > 0`. -/
  nonempty : vs ≠ []
  /-- `concatable<Views...>`. -/
  concatable : Concatable crw rs

/-- [range.concat.view]/6: `concat_view(Views... views)` initializes `views_`
with `std::move(views)...`. -/
def ConcatView.mk {α : Type} (vs : List (Under α)) (h : vs ≠ []) : ConcatView α :=
  ⟨vs, h⟩

theorem ConcatView.mk_views {α : Type} (vs : List (Under α)) (h : vs ≠ []) :
    (ConcatView.mk vs h).views = vs := rfl

/-- [range.concat.view]/9: `size()` is the sum of the sizes of the views, as
`make-unsigned-like-t<common_type_t<...>>`; in the model the sizes are natural
numbers and the sum is the size of the concatenation. -/
def ConcatView.sizeOf (P : ConcatView α) : Nat := Pack.size P

/-- [range.concat.view]/10: `reserve_hint()` is the sum of the
`ranges::reserve_hint` of the views. -/
def ConcatView.reserveHintOf (P : ConcatView α) : Nat := Pack.reserveHint P

/-- `size()` is the number of elements presented. -/
theorem ConcatView.size_eq (P : ConcatView α) : P.sizeOf = P.elems.length := P.size_eq_length

/-- For ranges on which `ranges::size` is valid, `ranges::reserve_hint` equals
`ranges::size` ([range.prim.size.hint]/2), so `reserve_hint()` equals `size()`. -/
theorem ConcatView.reserveHint_eq (P : ConcatView α) : P.reserveHintOf = P.sizeOf := by
  simp only [reserveHintOf, sizeOf, Pack.reserveHint, Pack.size, Pack.offsetOf_eq_list, offsetOfList]
  show (List.map Under.reserveHint P.views).sum =
    (List.map Under.size (List.take P.views.length P.views)).sum
  rw [List.take_length]
  induction P.views with
  | nil => rfl
  | cons u vs ih =>
      simp only [List.map_cons, List.sum_cons, Under.reserveHint]
      rw [← ih]

end CppStd.Ranges.Part05
