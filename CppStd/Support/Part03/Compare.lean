import CppStd.Support.Part03.Categories

/-!
# [cmp], [compare.syn], [cmp.common], [cmp.result]

The header `<compare>`: named comparison functions, the common comparison
category, and the result type of a three-way comparison.
-/

namespace CppStd.Support.Part03

/-! ## [compare.syn] Header `<compare>` synopsis -/

/-- [compare.syn]/1: the kinds of entities the header `<compare>` provides
"for use primarily in connection with the three-way comparison operator". -/
inductive CompareEntity where
  /-- `partial_ordering`, `weak_ordering`, `strong_ordering`. -/
  | categoryType : CompareEntity
  /-- `is_eq`, `is_neq`, `is_lt`, `is_lteq`, `is_gt`, `is_gteq`. -/
  | namedComparison : String → CompareEntity
  /-- `common_comparison_category`, `common_comparison_category_t`. -/
  | commonComparisonCategory : CompareEntity
  /-- `three_way_comparable`, `three_way_comparable_with`. -/
  | concept : String → CompareEntity
  /-- `compare_three_way_result`, `compare_three_way_result_t`. -/
  | compareThreeWayResult : CompareEntity
  /-- `compare_three_way`. -/
  | compareThreeWay : CompareEntity
  /-- The six customization point objects. -/
  | cpo : String → CompareEntity
  /-- `type_order`, `type_order_v`. -/
  | typeOrder : CompareEntity
  deriving Repr, DecidableEq

/-- [compare.syn]/1: the synopsis of `<compare>`, in order. All of it is
freestanding. -/
def compareSynopsis : List CompareEntity :=
  [.categoryType, .namedComparison "is_eq", .namedComparison "is_neq",
   .namedComparison "is_lt", .namedComparison "is_lteq", .namedComparison "is_gt",
   .namedComparison "is_gteq", .commonComparisonCategory, .concept "three_way_comparable",
   .concept "three_way_comparable_with", .compareThreeWayResult, .compareThreeWay,
   .cpo "strong_order", .cpo "weak_order", .cpo "partial_order",
   .cpo "compare_strong_order_fallback", .cpo "compare_weak_order_fallback",
   .cpo "compare_partial_order_fallback", .typeOrder]

/-- The six named comparison functions of [compare.syn]/1, each taking a
`partial_ordering` and comparing it with literal `0`. -/
def is_eq (cmp : PartialOrdering) : Bool := cmp.eq0
/-- `is_neq(cmp)`: `cmp != 0`. -/
def is_neq (cmp : PartialOrdering) : Bool := !cmp.eq0
/-- `is_lt(cmp)`: `cmp < 0`. -/
def is_lt (cmp : PartialOrdering) : Bool := cmp.lt0
/-- `is_lteq(cmp)`: `cmp <= 0`. -/
def is_lteq (cmp : PartialOrdering) : Bool := cmp.le0
/-- `is_gt(cmp)`: `cmp > 0`. -/
def is_gt (cmp : PartialOrdering) : Bool := cmp.gt0
/-- `is_gteq(cmp)`: `cmp >= 0`. -/
def is_gteq (cmp : PartialOrdering) : Bool := cmp.ge0

-- The named comparison functions on the four valid values.
#guard is_eq PartialOrdering.less = false
#guard is_eq PartialOrdering.equivalent = true
#guard is_eq PartialOrdering.greater = false
#guard is_eq PartialOrdering.unordered = false
#guard is_lt PartialOrdering.less = true
#guard is_lteq PartialOrdering.less = true
#guard is_gt PartialOrdering.greater = true
#guard is_gteq PartialOrdering.greater = true
#guard is_neq PartialOrdering.unordered = true
#guard is_lt PartialOrdering.unordered = false
#guard is_gteq PartialOrdering.unordered = false

theorem is_neq_eq (cmp : PartialOrdering) : is_neq cmp = !is_eq cmp := rfl

/-- `is_lt` and `is_gteq` are complementary on ordered values. -/
theorem is_lt_not_gteq {cmp : PartialOrdering} (h : cmp.isOrdered = true) :
    is_lt cmp = !is_gteq cmp := PartialOrdering.lt0_not_ge0_of_ordered cmp h

theorem is_lteq_not_gt {cmp : PartialOrdering} (h : cmp.isOrdered = true) :
    is_lteq cmp = !is_gt cmp := PartialOrdering.le0_not_gt0_of_ordered cmp h

/-- Every ordered value satisfies exactly one of `is_lt`, `is_eq`, `is_gt`. -/
theorem is_lt_eq_or_gt {cmp : PartialOrdering} (h : cmp.isOrdered = true) :
    (is_lt cmp = true ∧ is_eq cmp = false ∧ is_gt cmp = false) ∨
    (is_eq cmp = true ∧ is_lt cmp = false ∧ is_gt cmp = false) ∨
    (is_gt cmp = true ∧ is_lt cmp = false ∧ is_eq cmp = false) := by
  rcases Int.lt_or_eq_or_gt cmp.value with h1 | h1 | h1
  · have e := Int.lt_zero_excl cmp.value h1
    exact Or.inl ⟨by simp [is_lt, PartialOrdering.lt0, h1, h], by simp [is_eq, PartialOrdering.eq0, e.1],
      by simp [is_gt, PartialOrdering.gt0, e.2]⟩
  · have e := Int.eq_zero_excl cmp.value h1
    exact Or.inr (Or.inl ⟨by simp [is_eq, PartialOrdering.eq0, h1, h], by simp [is_lt, PartialOrdering.lt0, e.1],
      by simp [is_gt, PartialOrdering.gt0, e.2]⟩)
  · have e := Int.gt_zero_excl cmp.value h1
    exact Or.inr (Or.inr ⟨by simp [is_gt, PartialOrdering.gt0, h1, h], by simp [is_lt, PartialOrdering.lt0, e.1],
      by simp [is_eq, PartialOrdering.eq0, e.2]⟩)

/-! ## [cmp.common] Class template `common_comparison_category` -/

/-- [cmp.common]/1 note: a comparison category type is *stronger* than another
if they are distinct and a value of the former converts to the latter:
`strong_ordering` converts to `weak_ordering` and `partial_ordering`,
`weak_ordering` to `partial_ordering`. -/
def ComparisonCategory.convertsTo : ComparisonCategory → ComparisonCategory → Bool
  | .strongOrd, _ => true
  | .weakOrd, .weakOrd => true
  | .weakOrd, .partialOrd => true
  | .partialOrd, .partialOrd => true
  | _, _ => false

/-- [cmp.common]/2: the member `type` of `common_comparison_category<Ts...>` is
the strongest category to which all arguments convert, or `void` if any
argument is not a comparison category type. -/
inductive CommonComparisonCategory where
  /-- A comparison category type. -/
  | categoryType (c : ComparisonCategory)
  /-- `void`. -/
  | void
  deriving Repr, DecidableEq

/-- The weakest of two categories (the strongest type both convert to). -/
def ComparisonCategory.common (a b : ComparisonCategory) : ComparisonCategory :=
  match a, b with
  | .partialOrd, _ | _, .partialOrd => .partialOrd
  | .weakOrd, _ | _, .weakOrd => .weakOrd
  | .strongOrd, .strongOrd => .strongOrd

/-- Combining an accumulated category with one more argument. -/
def CommonComparisonCategory.concat (b : CommonComparisonCategory) (o : Option ComparisonCategory) :
    CommonComparisonCategory :=
  match b, o with
  | .void, _ => .void
  | _, none => .void
  | .categoryType d, some c => .categoryType (c.common d)

/-- [cmp.common]/2: `common_comparison_category<Ts...>::type`. Each element of
`Ts` is classified by `categoryOf`: `none` for a type that is not a comparison
category type. -/
def commonComparisonCategory (categoryOf : α → Option ComparisonCategory) :
    List α → CommonComparisonCategory
  | [] => .categoryType .strongOrd
  | t :: ts => CommonComparisonCategory.concat (commonComparisonCategory categoryOf ts) (categoryOf t)

theorem CommonComparisonCategory.concat_eq_categoryType {b : CommonComparisonCategory}
    {o : Option ComparisonCategory} {d : ComparisonCategory} (h : b.concat o = .categoryType d) :
    ∃ x c, b = .categoryType x ∧ o = some c ∧ d = c.common x := by
  cases b with
  | void => exact absurd h (by simp [concat])
  | categoryType x =>
    cases o with
    | none => exact absurd h (by simp [concat])
    | some c =>
      simp only [concat, CommonComparisonCategory.categoryType.injEq] at h
      exact ⟨x, c, rfl, rfl, h.symm⟩

/-- The empty pack gives `strong_ordering`. -/
theorem commonComparisonCategory_nil (categoryOf : α → Option ComparisonCategory) :
    commonComparisonCategory categoryOf [] = .categoryType .strongOrd := rfl

/-- Any non-category argument gives `void`. -/
theorem commonComparisonCategory_of_none {categoryOf : α → Option ComparisonCategory}
    {t : α} (h : categoryOf t = none) (ts : List α) :
    commonComparisonCategory categoryOf (t :: ts) = .void := by
  simp only [commonComparisonCategory, h]
  cases hh : commonComparisonCategory categoryOf ts <;> rfl

/-- Every argument converts to the result. -/
theorem commonComparisonCategory_converts {categoryOf : α → Option ComparisonCategory}
    (ts : List α) (t : α) (ht : t ∈ ts) (hc : categoryOf t = some c) :
    ∀ d, commonComparisonCategory categoryOf ts = .categoryType d → c.convertsTo d = true := by
  induction ts with
  | nil => cases ht
  | cons t' ts ih =>
    rcases List.mem_cons.mp ht with rfl | ht'
    · intro d hr
      rw [commonComparisonCategory, hc] at hr
      obtain ⟨x, c', hb, ho, hd⟩ := CommonComparisonCategory.concat_eq_categoryType hr
      simp only [Option.some.injEq] at ho; subst ho; subst hd
      cases c <;> cases x <;> decide
    · intro d hr
      rw [commonComparisonCategory] at hr
      obtain ⟨x, c', hb, ho, hd⟩ := CommonComparisonCategory.concat_eq_categoryType hr
      have h1 : c.convertsTo x = true := ih ht' x hb
      subst hd
      cases c <;> cases c' <;> cases x <;>
        first | decide | exact absurd h1 (by decide)

/-- Both arguments convert to the common type, and the common type is the
strongest such: it converts to every category both arguments convert to. -/
theorem ComparisonCategory.common_converts (a b : ComparisonCategory) :
    a.convertsTo (a.common b) = true ∧ b.convertsTo (a.common b) = true ∧
    ∀ y : ComparisonCategory, a.convertsTo y = true → b.convertsTo y = true →
      (a.common b).convertsTo y = true := by
  cases a <;> cases b <;>
    exact ⟨by decide, by decide, fun y hy1 hy2 => by
      cases y <;> first | decide | exact absurd hy1 (by decide) | exact absurd hy2 (by decide)⟩

/-! ## [cmp.result] Result of three-way comparison -/

/-- [cmp.result]/1: behavior of a program that adds specializations of
`compare_three_way_result`. -/
def compareThreeWayResultSpecialization : BehaviorClass := .undefined

/-- [cmp.result]/2: whether `t <=> u` is well-formed as an unevaluated operand
for lvalues of types `T` and `U`, and the type it denotes when it is. -/
structure ThreeWayResult (Ty : Type) where
  /-- Whether `declval<const remove_reference_t<T>>() <=> declval<const remove_reference_t<U>>()`
  is well-formed. -/
  wellFormed : Ty → Ty → Prop
  /-- The type `decltype(t <=> u)` when well-formed. -/
  decltype : (T U : Ty) → wellFormed T U → Ty
  /-- Decidability of well-formedness (a compile-time property). -/
  wellFormedDecidable : (T U : Ty) → Decidable (wellFormed T U)

/-- [cmp.result]/2: `compare_three_way_result<T, U>`: the member `type` denotes
`decltype(t <=> u)` when `t <=> u` is well-formed; otherwise there is no
member `type`. -/
def compareThreeWayResult (r : ThreeWayResult Ty) (T U : Ty) : Option Ty :=
  letI := r.wellFormedDecidable T U
  if h : r.wellFormed T U then some (r.decltype T U h) else none

theorem compareThreeWayResult_type_iff (r : ThreeWayResult Ty) (T U : Ty) :
    (compareThreeWayResult r T U).isSome = true ↔ r.wellFormed T U := by
  letI := r.wellFormedDecidable T U
  simp only [compareThreeWayResult]
  split <;> simp [*]

theorem compareThreeWayResult_eq_none_iff (r : ThreeWayResult Ty) (T U : Ty) :
    compareThreeWayResult r T U = none ↔ ¬ r.wellFormed T U := by
  letI := r.wellFormedDecidable T U
  simp only [compareThreeWayResult]
  split <;> simp [*]

/-- `compare_three_way_result_t<T, U>` is the member `type`. -/
def compareThreeWayResultT (r : ThreeWayResult Ty) (T U : Ty) (h : r.wellFormed T U) : Ty :=
  r.decltype T U h

theorem compareThreeWayResultT_eq (r : ThreeWayResult Ty) (T U : Ty) (h : r.wellFormed T U) :
    compareThreeWayResult r T U = some (compareThreeWayResultT r T U h) := by
  letI := r.wellFormedDecidable T U
  simp only [compareThreeWayResult, dif_pos h, compareThreeWayResultT]

end CppStd.Support.Part03
