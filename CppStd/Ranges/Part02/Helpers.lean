import CppStd.Ranges.Part02.Common
import CppStd.Ranges.Part02.Subrange
import CppStd.Ranges.Part02.Adaptors

/-!
# [range.utility.general] General, [range.utility.helpers] Helper concepts

The exposition-only concepts of [range.utility.helpers] are defined in terms
of the library concepts of [range.range], [range.refinements],
[iterator.concepts] and [concepts.lang] and the type transformations of
[meta.trans] and [meta.unary]. Those are owned by other subclauses and enter
as a structure of facts about a universe `Ty` of types.
-/

namespace CppStd.Ranges.Part02

/-! ## [range.utility.general] -/

/- [range.utility.general]/1 states only that the components of [range.utility]
are general utilities for representing and manipulating ranges; it has no rule
to formalize (see the coverage file). -/

/-! ## [range.utility.helpers] -/

/-- Facts about types owned by other subclauses that the exposition-only
concepts of [range.utility.helpers]/1 are built from. -/
structure ConceptWorld where
  /-- Universe of C++ types. -/
  Ty : Type
  /-- `same_as<T, U>` ([concepts.same]). -/
  same_as : Ty → Ty → Bool
  same_as_refl : ∀ t, same_as t t = true
  same_as_symm : ∀ t u, same_as t u = true → same_as u t = true
  /-- `const R` ([basic.type.qualifier]); top-level qualifiers collapse. -/
  const : Ty → Ty
  const_const : ∀ t, const (const t) = const t
  /-- `remove_cv_t`, `remove_cvref_t`, `decay_t` ([meta.unary]). -/
  remove_cv_t : Ty → Ty
  remove_cvref_t : Ty → Ty
  decay_t : Ty → Ty
  /-- `is_pointer_v` ([meta.unary.prop]). -/
  is_pointer_v : Ty → Bool
  /-- `remove_pointer_t` ([meta.unary]). -/
  remove_pointer_t : Ty → Ty
  /-- `convertible_to<From, To>` ([concept.convertible]). -/
  convertible_to : Ty → Ty → Bool
  /-- `view<R>`, `range<R>`, `input_range<R>` ([range.view], [range.range], [range.refinements]). -/
  view : Ty → Bool
  range : Ty → Bool
  input_range : Ty → Bool
  /-- `input_iterator<I>` ([iterator.concepts.input]). -/
  input_iterator : Ty → Bool
  /-- `move_constructible<T>` ([concept.moveconstructible]). -/
  move_constructible : Ty → Bool
  /-- Whether the requires-expression `requires(const I i) { i.operator->(); }`
  is satisfied. -/
  has_operator_arrow : Ty → Bool
  /-- `is_reference_v<T>` ([meta.unary.prop]). -/
  is_reference_v : Ty → Bool
  /-- `iterator_t<R>`, `sentinel_t<R>` ([range.range]/`iterator_t`). -/
  iterator_t : Ty → Ty
  sentinel_t : Ty → Ty
  /-- `range_reference_t<R>`, `range_rvalue_reference_t<R>` ([range.range]). -/
  range_reference_t : Ty → Ty
  range_rvalue_reference_t : Ty → Ty

namespace ConceptWorld

/-- [range.utility.helpers]/1: `simple-view<R>` is
`view<R> && range<const R> && same_as<iterator_t<R>, iterator_t<const R>> &&
same_as<sentinel_t<R>, sentinel_t<const R>>`. -/
def simpleView (w : ConceptWorld) (R : w.Ty) : Bool :=
  w.view R && w.range (w.const R) && w.same_as (w.iterator_t R) (w.iterator_t (w.const R)) &&
    w.same_as (w.sentinel_t R) (w.sentinel_t (w.const R))

/-- [range.utility.helpers]/1: `has-arrow<I>` is
`input_iterator<I> && (is_pointer_v<I> || requires(const I i) { i.operator->(); })`. -/
def hasArrow (w : ConceptWorld) (I : w.Ty) : Bool :=
  w.input_iterator I && (w.is_pointer_v I || w.has_operator_arrow I)

/-- [range.utility.helpers]/1: `different-from<T, U>` is
`!same_as<remove_cvref_t<T>, remove_cvref_t<U>>`. -/
def differentFrom (w : ConceptWorld) (T U : w.Ty) : Bool :=
  !w.same_as (w.remove_cvref_t T) (w.remove_cvref_t U)

/-- [range.utility.helpers]/1: `range-with-movable-references<R>` is
`input_range<R> && move_constructible<range_reference_t<R>> &&
move_constructible<range_rvalue_reference_t<R>>`. -/
def rangeWithMovableReferences (w : ConceptWorld) (R : w.Ty) : Bool :=
  w.input_range R && w.move_constructible (w.range_reference_t R) &&
    w.move_constructible (w.range_rvalue_reference_t R)

/-! ### Consequences -/

theorem simpleView_view (w : ConceptWorld) {R : w.Ty} (h : w.simpleView R = true) :
    w.view R = true := by simp [simpleView] at h; exact h.1.1.1

theorem simpleView_range_const (w : ConceptWorld) {R : w.Ty} (h : w.simpleView R = true) :
    w.range (w.const R) = true := by simp [simpleView] at h; exact h.1.1.2

theorem hasArrow_inputIterator (w : ConceptWorld) {I : w.Ty} (h : w.hasArrow I = true) :
    w.input_iterator I = true := by simp [hasArrow] at h; exact h.1

/-- A pointer type has `operator->`. -/
theorem hasArrow_of_pointer (w : ConceptWorld) {I : w.Ty} (hi : w.input_iterator I = true)
    (hp : w.is_pointer_v I = true) : w.hasArrow I = true := by
  simp [hasArrow, hi, hp]

/-- `different-from` is irreflexive. -/
theorem differentFrom_self (w : ConceptWorld) (T : w.Ty) : w.differentFrom T T = false := by
  simp [differentFrom, w.same_as_refl]

/-- `different-from` is symmetric. -/
theorem differentFrom_symm (w : ConceptWorld) {T U : w.Ty} (h : w.differentFrom T U = true) :
    w.differentFrom U T = true := by
  simp only [differentFrom, Bool.not_eq_true'] at h ⊢
  rw [← Bool.not_eq_true]
  intro h'
  rw [w.same_as_symm _ _ h'] at h
  exact Bool.noConfusion h

/-- `different-from` is not transitive: two types both different from a third
may be the same type (`int`, `int`, `double`). -/
theorem differentFrom_not_transitive :
    ∃ (w : ConceptWorld) (T U V : w.Ty),
      w.differentFrom T U = true ∧ w.differentFrom U V = true ∧ w.differentFrom T V = false := by
  refine ⟨⟨Bool, fun a b => a == b, ?_, ?_, id, fun _ => rfl, id, id, id, fun _ => false, id,
    fun _ _ => false, fun _ => false, fun _ => false, fun _ => false, fun _ => false,
    fun _ => false, fun _ => false, id, id, id, id, id⟩, true, false, true, ?_, ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro a b h; cases a <;> cases b <;> simp_all
  · simp [differentFrom]
  · simp [differentFrom]
  · simp [differentFrom]

theorem rangeWithMovableReferences_inputRange (w : ConceptWorld) {R : w.Ty}
    (h : w.rangeWithMovableReferences R = true) : w.input_range R = true := by
  simp [rangeWithMovableReferences] at h; exact h.1.1

/-- The concepts are Boolean-valued, hence decidable. -/
example (w : ConceptWorld) (R : w.Ty) : Decidable (w.simpleView R = true) := inferInstance

end ConceptWorld

/-! ## [range.utility.general]/1 -/

/-- [range.utility.general]/1: the components of [range.utility] are general
utilities for *representing* ranges (views and view-like types such as
`subrange`, `empty_view`, `single_view`, `iota_view`, `repeat_view`) or for
*manipulating* ranges (adaptors and adaptor closures). A type that represents
a range of `Elem` exposes the sequence of its elements. -/
class RangeRepresentation (V Elem : Type) where
  /-- The elements of the range, in order. -/
  elements : V → List Elem

/-- A utility that manipulates ranges of type `R` maps every range to a range. -/
class RangeManipulation (F R : Type) where
  /-- Apply the utility to a range. -/
  manipulate : F → R → R

instance : RangeRepresentation (EmptyView Int) Int where
  elements _ := []

instance : RangeRepresentation (SingleView T) T where
  elements := SingleView.toList

instance : RangeRepresentation (IotaView Int Int) Int where
  elements v := iotaList v.value v.bound

instance : RangeRepresentation (RepeatView Int Int) Int where
  elements := RepeatView.toList

/-- A `subrange` over the integer iterator model represents the elements its
iterator passes over from `begin()` to `end()`. -/
instance : RangeRepresentation (Subrange Int Int .unsized) Int where
  elements s := (List.range' s.begin_.toNat s.size_).map (fun (k : Nat) => (k : Int))

/-- A range adaptor closure manipulates ranges: applying it to a range yields
a range (of the same type when the closure is an endomorphism). -/
instance {R : Type} : RangeManipulation (RangeAdaptorClosure R R) R where
  manipulate c r := c.call r

/-- Composing two manipulating utilities yields a manipulating utility. -/
theorem RangeManipulation.comp (c : RangeAdaptorClosure R R) (d : RangeAdaptorClosure R R) (r : R) :
    (inferInstance : RangeManipulation (RangeAdaptorClosure R R) R).manipulate
      (ComposedClosure.toClosure ⟨d, c⟩) r =
      (inferInstance : RangeManipulation (RangeAdaptorClosure R R) R).manipulate d
        ((inferInstance : RangeManipulation (RangeAdaptorClosure R R) R).manipulate c r) := rfl

/-- Every component of [range.utility] is a range utility: it represents or
manipulates ranges. The classification of the models of this unit. -/
def isRangeUtility (represents manipulates : Bool) : Bool := represents || manipulates

theorem isRangeUtility_of_represents (m : Bool) : isRangeUtility true m = true := by
  simp [isRangeUtility]

theorem isRangeUtility_of_manipulates (r : Bool) : isRangeUtility r true = true := by
  simp [isRangeUtility]

end CppStd.Ranges.Part02
