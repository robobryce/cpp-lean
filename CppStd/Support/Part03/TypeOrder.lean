import CppStd.Support.Part03.Concept
import CppStd.Core

/-!
# [compare.type] Type ordering
-/

namespace CppStd.Support.Part03

/-- [compare.type]/1: `type_order<T, U>` denotes a `strong_ordering` value
that is consistent with the ordering of types `T` and `U` described below. -/
def typeOrderBehavior : BehaviorClass := .unspecified

/-- [compare.type]/2: the rank of a (cv-unqualified) fundamental type in the
ordering `bool`, `char`, `signed char`, `unsigned char`, `short`,
`unsigned short`, `int`, `unsigned int`, `long`, `unsigned long`,
`long long`, `unsigned long long`, `float`, `double`, `long double`; `none`
for every other type (extended integer and floating-point types, and
user-defined types), whose order is unspecified. -/
def typeOrderRank : Fundamental → Option Nat
  | .bool => some 0
  | .char => some 1
  | .signedChar => some 2
  | .unsignedChar => some 3
  | .short => some 4
  | .unsignedShort => some 5
  | .int => some 6
  | .unsignedInt => some 7
  | .long => some 8
  | .unsignedLong => some 9
  | .longLong => some 10
  | .unsignedLongLong => some 11
  | .float => some 12
  | .double => some 13
  | .longDouble => some 14
  | _ => none

/-- [compare.type]/2: the order induced by the ranks: `strong_ordering::less`
if `T` precedes `U`, `equivalent` if `T` and `U` are the same type,
`greater` otherwise. `none` when either type has no rank. -/
def typeOrderOrd (T U : Fundamental) : Option Ord :=
  match typeOrderRank T, typeOrderRank U with
  | some r, some s => some (if r < s then Ord.less else if r = s then Ord.equal else Ord.greater)
  | _, _ => none

/-- [compare.type]/1: the set of `strong_ordering` values `type_order<T, U>`
may denote: exactly one value for ranked types, any value when the order is
unspecified. -/
def typeOrderV (T U : Fundamental) : StrongOrdering → Prop :=
  match typeOrderOrd T U with
  | some o => fun v => v = StrongOrdering.ofOrd o
  | none => fun _ => True

theorem typeOrderV_eq_of_ranked {T U : Fundamental} {o : Ord} (h : typeOrderOrd T U = some o)
    (v : StrongOrdering) : typeOrderV T U v ↔ v = StrongOrdering.ofOrd o := by
  simp only [typeOrderV, h]

theorem typeOrderV_of_unranked {T U : Fundamental} (h : typeOrderOrd T U = none) (v : StrongOrdering) :
    typeOrderV T U v := by
  simp only [typeOrderV, h]

/-- Unspecified: at least one of the types has no rank. -/
theorem typeOrderOrd_eq_none_iff {T U : Fundamental} :
    typeOrderOrd T U = none ↔ typeOrderRank T = none ∨ typeOrderRank U = none := by
  cases hT : typeOrderRank T <;> cases hU : typeOrderRank U <;> simp [typeOrderOrd, hT, hU]

theorem typeOrderOrd_of_ranked {T U : Fundamental} {r s : Nat} (hr : typeOrderRank T = some r)
    (hs : typeOrderRank U = some s) :
    typeOrderOrd T U = some (if r < s then Ord.less else if r = s then Ord.equal else Ord.greater) := by
  simp only [typeOrderOrd, hr, hs]

/-- `strong_ordering` values built from `Ord` are distinct. -/
theorem StrongOrdering.ofOrd_inj {a b : Ord} : StrongOrdering.ofOrd a = StrongOrdering.ofOrd b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- `type_order<T, T>` is `strong_ordering::equivalent` for a ranked type `T`;
for an unranked type the order is unspecified. -/
theorem typeOrderV_refl {T : Fundamental} {r : Nat} (hr : typeOrderRank T = some r) (v : StrongOrdering) :
    typeOrderV T T v ↔ v = StrongOrdering.equivalent := by
  rw [typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hr hr)]
  simp only [Nat.lt_irrefl, ite_false, ite_true, StrongOrdering.equivalent]

/-- A value of `type_order<T, U>` exists and every denoted value is a valid
`strong_ordering` when the order is specified. -/
theorem typeOrderV_exists (T U : Fundamental) :
    typeOrderV T U StrongOrdering.equivalent ∨ ∃ o, typeOrderOrd T U = some o := by
  cases ho : typeOrderOrd T U with
  | none => left; exact typeOrderV_of_unranked ho _
  | some o => right; exact ⟨o, rfl⟩

/-- Ranked types are totally ordered by rank: exactly one of `less`,
`equivalent`, `greater` is denoted. -/
theorem typeOrderV_trichotomy {T U : Fundamental} {r s : Nat} (hr : typeOrderRank T = some r)
    (hs : typeOrderRank U = some s) :
    typeOrderV T U StrongOrdering.less ∨ typeOrderV T U StrongOrdering.equivalent ∨
      typeOrderV T U StrongOrdering.greater := by
  simp only [typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hr hs)]
  rcases Nat.lt_trichotomy r s with h | h | h
  · left; simp [h]; rfl
  · right; left; subst h; simp; rfl
  · right; right
    rw [if_neg (show ¬ (r < s : Prop) from by omega), if_neg (show ¬ (r = s : Prop) from by omega)]
    rfl

/-- Antisymmetry: `type_order<T, U>` is `less` iff `type_order<U, T>` is
`greater`. -/
theorem typeOrderV_antisymm {T U : Fundamental} {r s : Nat} (hr : typeOrderRank T = some r)
    (hs : typeOrderRank U = some s) :
    typeOrderV T U StrongOrdering.less ↔ typeOrderV U T StrongOrdering.greater := by
  have h1 : typeOrderV T U StrongOrdering.less ↔
      StrongOrdering.less = StrongOrdering.ofOrd (if r < s then Ord.less else if r = s then Ord.equal
        else Ord.greater) := typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hr hs) StrongOrdering.less
  have h2 : typeOrderV U T StrongOrdering.greater ↔
      StrongOrdering.greater = StrongOrdering.ofOrd (if s < r then Ord.less else if s = r then Ord.equal
        else Ord.greater) := typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hs hr) StrongOrdering.greater
  rw [h1, h2]
  rcases Nat.lt_trichotomy r s with h | h | h
  · have hlt : (r < s : Prop) := h
    have hgt : ¬ (s < r : Prop) := by omega
    have heq : ¬ (s = r : Prop) := by omega
    rw [if_pos hlt, if_neg hgt, if_neg heq]
    constructor <;> intro _ <;> rfl
  · subst h
    rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
    constructor <;> intro h' <;> first | rfl | exact absurd h' (by decide)
  · have hlt : (s < r : Prop) := h
    have hgt : ¬ (r < s : Prop) := by omega
    have heq : ¬ (r = s : Prop) := by omega
    rw [if_neg hgt, if_neg heq, if_pos hlt]
    constructor <;> intro h' <;> exact absurd h' (by decide)

/-- Transitivity: if `T` precedes `U` and `U` precedes `W`, then `T` precedes `W`,
provided the intermediate type `U` is ranked (otherwise the order is
unspecified). -/
theorem typeOrderV_trans {T U W : Fundamental} (hU : typeOrderRank U ≠ none)
    (h1 : typeOrderV T U StrongOrdering.less) (h2 : typeOrderV U W StrongOrdering.less) :
    typeOrderV T W StrongOrdering.less := by
  cases hrT : typeOrderRank T with
  | none => exact typeOrderV_of_unranked (typeOrderOrd_eq_none_iff.mpr (Or.inl hrT)) _
  | some r =>
    cases hrW : typeOrderRank W with
    | none => exact typeOrderV_of_unranked (typeOrderOrd_eq_none_iff.mpr (Or.inr hrW)) _
    | some w =>
      cases hru : typeOrderRank U with
      | none => exact absurd hru hU
      | some u =>
        rw [typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hrT hru), StrongOrdering.less,
          StrongOrdering.ofOrd_inj] at h1
        rw [typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hru hrW), StrongOrdering.less,
          StrongOrdering.ofOrd_inj] at h2
        have key : ∀ (x y : Nat), Ord.less = (if x < y then Ord.less else if x = y then Ord.equal
            else Ord.greater) → x < y := by
          intro x y h
          rcases Nat.lt_or_ge x y with hlt | hge
          · exact hlt
          · rcases Nat.eq_or_lt_of_le hge with h' | h'
            · subst h'; rw [if_neg (Nat.lt_irrefl _), if_pos rfl] at h; exact absurd h (by decide)
            · rw [if_neg (by omega : ¬ x < y), if_neg (by omega : ¬ x = y)] at h
              exact absurd h (by decide)
        have hlt1 : r < u := key r u h1
        have hlt2 : u < w := key u w h2
        rw [typeOrderV_eq_of_ranked (typeOrderOrd_of_ranked hrT hrW), if_pos (by omega : r < w)]
        rfl

/-- Irreflexivity on ranked types: `T` does not precede itself. -/
theorem typeOrderV_irrefl {T : Fundamental} {r : Nat} (hr : typeOrderRank T = some r) :
    ¬ typeOrderV T T StrongOrdering.less := by
  rw [typeOrderV_refl hr]
  decide

/-! ### The `type_order` template -/

/-- [compare.type]/2: `type_order<T, U>` is a class template with a
`static constexpr strong_ordering value`, `value_type = strong_ordering`,
a `constexpr` conversion to `value_type` and a `constexpr` call operator. -/
structure TypeOrder (T U : Type) where
  /-- `type_order<T, U>::value`. -/
  value : StrongOrdering
  deriving Repr

/-- `type_order<T, U>::value_type` is `strong_ordering`. -/
abbrev TypeOrder.valueType (_ : Type) := StrongOrdering

/-- `operator value_type() const noexcept` returns `value`. -/
def TypeOrder.toValueType (t : TypeOrder T U) : TypeOrder.valueType T := t.value

/-- `operator()() const noexcept` returns `value`. -/
def TypeOrder.call (t : TypeOrder T U) : TypeOrder.valueType T := t.value

theorem TypeOrder.toValueType_eq (t : TypeOrder T U) : t.toValueType = t.value := rfl
theorem TypeOrder.call_eq (t : TypeOrder T U) : t.call = t.value := rfl

/-- `type_order_v<T, U>` is `type_order<T, U>::value`. -/
def typeOrderV' (t : TypeOrder T U) : StrongOrdering := t.value

/-- [compare.type]/2: a program that declares an explicit or
specialized declaration of `type_order` is ill-formed. -/
def typeOrderSpecialization : Conformance := .illFormed

/-- A declaration in a program, with its name and whether it is an explicit or
specialized declaration of the template it names. -/
structure Declaration where
  /-- The declared name. -/
  name : String
  /-- Whether it is a specialization. -/
  isSpecialization : Bool
  deriving Repr

/-- Whether a declaration specializes `type_order`. -/
def specializesTypeOrder (d : Declaration) : Bool :=
  d.name == "type_order" && d.isSpecialization

theorem typeOrder_specialization_illFormed (d : Declaration) (h : specializesTypeOrder d = true) :
    ∀ p : List Declaration, d ∈ p → typeOrderSpecialization = Conformance.illFormed := by
  intro p _; rfl

theorem specializesTypeOrder_self :
    specializesTypeOrder ⟨"type_order", true⟩ = true := by decide

theorem specializesTypeOrder_not_specialization :
    specializesTypeOrder ⟨"type_order", false⟩ = false := by decide

theorem specializesTypeOrder_other_name :
    specializesTypeOrder ⟨"other", true⟩ = false := by decide

/-- A type is either complete or incomplete. -/
structure CppType where
  /-- The entity the type denotes. -/
  entity : Fundamental
  /-- Whether the type is complete. -/
  complete : Bool
  deriving Repr

/-- [compare.type]/3: `type_order` may be instantiated with incomplete types:
the rank of the entity is used regardless of completeness. -/
def typeOrderInstantiable (T U : CppType) : Bool := true

theorem typeOrderInstantiable_incomplete (T U : CppType) (hT : T.complete = false)
    (hU : U.complete = false) : typeOrderInstantiable T U = true := rfl

/-- The value of `type_order<T, U>` for a C++ type is determined by the entity's
rank, for complete and incomplete types alike. -/
def cppTypeOrder (T U : CppType) : Option StrongOrdering :=
  (typeOrderOrd T.entity U.entity).map StrongOrdering.ofOrd

theorem cppTypeOrder_indep_of_completeness (T U : CppType) (b₁ b₂ : Bool) :
    cppTypeOrder { T with complete := b₁ } { U with complete := b₂ } = cppTypeOrder T U := rfl

/-- [compare.type]/4 (*Recommended*): the order should be lexicographical on
parameter-type-lists and template argument lists. -/
def rankList (ts : List CppType) : Option (List Nat) :=
  ts.foldr (fun t acc => (typeOrderRank t.entity).bind fun r => acc.map (r :: ·)) (some [])

/-- Lexicographic comparison of rank lists. -/
def listLex (xs ys : List Nat) : Ord :=
  match xs, ys with
  | [], [] => .equal
  | [], _ => .less
  | _, [] => .greater
  | x :: xs', y :: ys' => if x < y then .less else if y < x then .greater else listLex xs' ys'

theorem listLex_refl (xs : List Nat) : listLex xs xs = .equal := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listLex, ih]; split <;> simp_all

theorem listLex_antisymm (xs ys : List Nat) (h : listLex xs ys = .less) : listLex ys xs = .greater := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp only [listLex] at h; exact absurd h (by decide)
    | cons y ys => simp only [listLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp only [listLex] at h; exact absurd h (by decide)
    | cons y ys =>
      simp only [listLex] at h
      by_cases hxy : x < y
      · rw [if_pos hxy] at h
        simp only [listLex]
        rw [if_neg (by omega : ¬ y < x), if_pos hxy]
      · by_cases hyx : y < x
        · rw [if_neg hxy, if_pos hyx] at h; exact absurd h (by decide)
        · rw [if_neg hxy, if_neg hyx] at h
          simp only [listLex]
          rw [if_neg hyx, if_neg hxy, ih ys h]

/-- Lexicographic order is trichotomous. -/
theorem listLex_trichotomy (xs ys : List Nat) :
    listLex xs ys = .less ∨ listLex xs ys = .equal ∨ listLex xs ys = .greater := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y ys => exact Or.inl rfl
  | cons x xs ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr rfl)
    | cons y ys =>
      simp only [listLex]
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inr rfl)
        · exact ih ys

/-- The recommended order on parameter-type-lists: lexicographic on the ranks
of the parameter types. -/
def lexicographicTypeOrder (xs ys : List CppType) : Ord :=
  match rankList xs, rankList ys with
  | some rs, some ss => listLex rs ss
  | _, _ => .equal

theorem lexicographicTypeOrder_refl (xs : List CppType) {rs : List Nat}
    (h : rankList xs = some rs) : lexicographicTypeOrder xs xs = .equal := by
  simp only [lexicographicTypeOrder, h]
  exact listLex_refl rs

def lexicographicRecommendation : String := "lexicographic on parameter-type-lists and template argument lists"

end CppStd.Support.Part03
